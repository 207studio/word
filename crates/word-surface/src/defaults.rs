use crate::surface::{needs_value_hoist, visit_refinement_mut};
use std::collections::{BTreeMap, HashMap, HashSet};
use word_ast::ast::*;

const PREFIX: &str = "__default$";
const MAX_EXPANSIONS: usize = 65536;
const MAX_NODES: usize = 1 << 22;
pub(crate) const MAX_CONTROL_STEPS: usize = 8192;
const FUNCTION_STEPS: usize = 1024;
const MERGED_VALUE_WORK: usize = 60_000;
const MAX_CONTROL_WORK: usize = MAX_CONTROL_STEPS * (MAX_CONTROL_STEPS + FUNCTION_STEPS);
const NESTED_WEIGHT: usize = 2;
const ITEMS_PER_STEP: usize = 8;
const PLAIN_CALL_ITEMS: usize = 4;
const LITERAL_STEPS: usize = 4;

#[derive(Clone, Copy, Default)]
struct Control {
    present: bool,
    outer: usize,
    nested: usize,
    values: usize,
    merged: usize,
}

impl Control {
    fn steps(n: usize) -> Self {
        Control {
            outer: n,
            ..Control::default()
        }
    }

    fn join(&mut self, other: Control) {
        self.present |= other.present;
        self.outer = self.outer.saturating_add(other.outer);
        self.nested = self.nested.saturating_add(other.nested);
        self.values = self.values.saturating_add(other.values);
        self.merged = self.merged.saturating_add(other.merged);
    }

    fn enclose(&mut self, body: Control) {
        self.nested = self
            .nested
            .saturating_add(body.outer)
            .saturating_add(body.nested);
        self.values = self.values.saturating_add(body.values);
        self.merged = self.merged.saturating_add(body.merged);
    }

    fn branch(&mut self, arms: usize) {
        self.present = true;
        self.outer = self.outer.saturating_add(arms).saturating_add(1);
        self.values = self.values.saturating_add(1);
    }

    fn work(self) -> usize {
        let steps = self
            .nested
            .saturating_mul(NESTED_WEIGHT)
            .saturating_add(self.outer);
        steps
            .saturating_mul(steps.saturating_add(FUNCTION_STEPS))
            .saturating_add(self.merged.saturating_mul(MERGED_VALUE_WORK))
    }
}

#[derive(Clone, Copy, Default)]
struct Cost {
    fields: usize,
    nodes: usize,
}

impl Cost {
    fn add(&mut self, other: Cost) {
        self.fields = self.fields.saturating_add(other.fields);
        self.nodes = self.nodes.saturating_add(other.nodes);
    }

    fn over_budget(self) -> bool {
        self.fields > MAX_EXPANSIONS || self.nodes > MAX_NODES
    }
}

enum DefaultValue {
    Pending(Expr),
    Visiting,
    Resolved {
        expr: Expr,
        control: Control,
        cost: Cost,
    },
}

#[derive(Default)]
struct Defaults<'a> {
    constants: HashMap<&'a str, &'a ConstDecl>,
    aliases: BTreeMap<String, ConstDecl>,
    fields: HashMap<&'a str, Vec<(&'a str, usize)>>,
    values: Vec<DefaultValue>,
    depth: usize,
    cost: Cost,
    control: Control,
    control_work: usize,
    expand: bool,
}

type Scope = HashSet<String>;

pub(crate) fn prepare(program: &mut Program) -> Result<(), String> {
    if !program
        .structs
        .iter()
        .any(|s| s.defaults.iter().any(Option::is_some))
    {
        return Ok(());
    }
    let mut pass = Defaults::default();
    for c in &program.consts {
        pass.constants.insert(&c.name, c);
    }
    for s in &program.structs {
        let mut fields = Vec::new();
        for ((field, _), default) in s.fields.iter().zip(&s.defaults) {
            if let Some(value) = default {
                fields.push((field.as_str(), pass.values.len()));
                pass.values.push(DefaultValue::Pending(value.clone()));
            }
        }
        if let Some((_, short)) = s.name.rsplit_once("::") {
            pass.fields.entry(short).or_insert_with(|| fields.clone());
        }
        pass.fields.insert(&s.name, fields);
    }
    for id in 0..pass.values.len() {
        pass.resolve(id)?;
    }
    pass.cost = Cost::default();
    let has_control = pass
        .values
        .iter()
        .any(|v| matches!(v, DefaultValue::Resolved { control, .. } if control.present));
    for expand in [false, true] {
        if expand && !has_control {
            break;
        }
        pass.expand = expand;
        for f in &mut program.functions {
            pass.function(&mut f.body)?;
        }
        for d in &mut program.drops {
            pass.function(&mut d.body)?;
        }
    }
    let Defaults {
        values, aliases, ..
    } = pass;
    let mut values = values.into_iter();
    for s in &mut program.structs {
        for default in s.defaults.iter_mut().take(s.fields.len()).flatten() {
            let Some(DefaultValue::Resolved { expr, .. }) = values.next() else {
                unreachable!()
            };
            *default = expr;
        }
    }
    program.consts.extend(aliases.into_values());
    Ok(())
}

impl<'a> Defaults<'a> {
    fn function(&mut self, body: &mut [Stmt]) -> Result<(), String> {
        self.control = Control::default();
        self.stmts(body, None)?;
        self.control_work = self.control_work.saturating_add(self.control.work());
        Ok(())
    }

    fn omitted(&self, name: &str, fields: &[(String, Expr)]) -> Vec<(&'a str, usize)> {
        self.fields
            .get(name)
            .or_else(|| self.fields.get(name.rsplit("::").next()?))
            .into_iter()
            .flatten()
            .filter(|(field, _)| !fields.iter().any(|(f, _)| f == field))
            .copied()
            .collect()
    }

    fn measure(&self, e: &Expr) -> Control {
        match &e.kind {
            ExprKind::Quantifier {
                lower, upper, body, ..
            } => self.operands([lower.as_ref(), upper.as_ref(), body.as_ref()]),
            ExprKind::BinOp(..) => {
                let mut rights = Vec::new();
                let mut cur = e;
                while let ExprKind::BinOp(op, l, r) = &cur.kind {
                    rights.push((*op, r.as_ref()));
                    cur = l;
                }
                let mut total = self.measure(cur);
                let mut hoistable = needs_value_hoist(cur);
                for (op, right) in rights.into_iter().rev() {
                    let right = self.measure(right);
                    if right.present && matches!(op, BinOp::And | BinOp::Or) {
                        total.enclose(right);
                        total.branch(2);
                    } else {
                        total.outer = total
                            .outer
                            .saturating_add(1 + usize::from(right.present && hoistable));
                        total.join(right);
                        total.merged = total.merged.saturating_add(total.values);
                    }
                    hoistable = true;
                }
                total
            }
            ExprKind::Index(l, r) => {
                let mut total = self.operands([l.as_ref(), r.as_ref()]);
                total.join(Control::steps(1));
                total
            }
            ExprKind::UnOp(_, x) | ExprKind::Cast(x, _) => {
                let mut total = self.measure(x);
                total.join(Control::steps(1));
                total
            }
            ExprKind::FieldAccess(x, _)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => self.measure(x),
            ExprKind::Call { args, .. } => {
                let mut total = self.operands(args);
                total.join(Control::steps(1));
                total.values = 0;
                total
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                let mut total = self.operands(std::iter::once(receiver.as_ref()).chain(args));
                total.join(Control::steps(1));
                total.values = 0;
                total
            }
            ExprKind::ArrayLit(items) => self.operands(items),
            ExprKind::StructLit { name, fields, .. } => {
                let mut total = self.operands(fields.iter().map(|(_, v)| v));
                let mut plain = 0usize;
                for (_, id) in self.omitted(name, fields) {
                    if let DefaultValue::Resolved { control, .. } = &self.values[id] {
                        if control.present {
                            total.outer = total.outer.saturating_add(usize::from(total.present));
                            total.join(*control);
                        } else if control.outer > 0 {
                            plain += PLAIN_CALL_ITEMS;
                        } else {
                            plain += 1;
                        }
                    }
                }
                total.join(Control::steps(plain / ITEMS_PER_STEP));
                total
            }
            ExprKind::EnumVariant { payload, .. } => payload
                .as_deref()
                .map_or_else(Control::default, |x| self.measure(x)),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                let mut total = self.measure(cond);
                total.values = 0;
                total.enclose(self.measure_stmts(then_body));
                total.enclose(self.measure_stmts(else_body));
                total.branch(2);
                total
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                let mut total = self.measure(scrutinee);
                total.values = 0;
                total.enclose(self.measure_arms(arms));
                total.branch(arms.len());
                total
            }
            ExprKind::Try(x) => {
                let mut total = self.measure(x);
                total.branch(2);
                total
            }
            ExprKind::Closure(_)
            | ExprKind::Var(_)
            | ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::RefSubject(_)
            | ExprKind::Float(_)
            | ExprKind::Str(_)
            | ExprKind::Bool(_)
            | ExprKind::Unit
            | ExprKind::NewResource { .. } => Control::default(),
        }
    }

    fn operands<'e>(&self, operands: impl IntoIterator<Item = &'e Expr>) -> Control {
        let mut total = Control::default();
        let mut count = 0usize;
        let mut hoistable = 0usize;
        let mut hoisted = 0usize;
        for operand in operands {
            let control = self.measure(operand);
            if control.present {
                hoisted = hoistable;
            }
            total.join(control);
            count += 1;
            hoistable += usize::from(needs_value_hoist(operand));
        }
        total.join(Control::steps(hoisted + count / ITEMS_PER_STEP));
        total
    }

    fn measure_arms(&self, arms: &[MatchArm]) -> Control {
        let mut total = Control::default();
        for arm in arms {
            if let Some(pattern) = &arm.pattern {
                total.join(self.measure(pattern));
            }
            total.join(self.measure_stmts(&arm.body));
        }
        total
    }

    fn measure_stmts(&self, stmts: &[Stmt]) -> Control {
        let mut total = Control::default();
        for stmt in stmts {
            if !matches!(stmt.kind, StmtKind::Expr(_)) {
                total.join(Control::steps(1));
            }
            match &stmt.kind {
                StmtKind::GhostLet { value, .. }
                | StmtKind::Let { value, .. }
                | StmtKind::Expr(value)
                | StmtKind::Return(value)
                | StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. } => total.join(self.measure(value)),
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    total.join(self.operands([index, value]));
                }
                StmtKind::LetMatch {
                    scrutinee, arms, ..
                }
                | StmtKind::Match { scrutinee, arms } => {
                    total.join(self.measure(scrutinee));
                    total.enclose(self.measure_arms(arms));
                    total.join(Control::steps(arms.len()));
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    total.join(self.measure(cond));
                    total.enclose(self.measure_stmts(then_body));
                    total.enclose(self.measure_stmts(else_body));
                    total.join(Control::steps(2));
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    total.enclose(self.measure_stmts(test_prefix));
                    for e in std::iter::once(cond).chain(invariants).chain(decreases) {
                        total.join(self.measure(e));
                    }
                    total.enclose(self.measure_stmts(body));
                    total.join(Control::steps(1));
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
        total
    }

    fn resolve(&mut self, id: usize) -> Result<(), String> {
        if matches!(self.values[id], DefaultValue::Resolved { .. }) {
            return Ok(());
        }
        let DefaultValue::Pending(mut expr) =
            std::mem::replace(&mut self.values[id], DefaultValue::Visiting)
        else {
            unreachable!()
        };
        let outer_cost = std::mem::take(&mut self.cost);
        self.depth += 1;
        self.expr(&mut expr, Some(&Scope::new()))?;
        self.depth -= 1;
        let control = self.measure(&expr);
        let cost = std::mem::replace(&mut self.cost, outer_cost);
        self.values[id] = DefaultValue::Resolved {
            expr,
            control,
            cost,
        };
        Ok(())
    }

    fn bind(&mut self, name: &mut String, span: Span) -> Result<(), String> {
        let Some(c) = self.constants.get(name.as_str()) else {
            return Err(format!("line {}:{}: unresolved name `{name}` in struct default; expected a module constant or a local binding", span.line, span.col));
        };
        if name.starts_with(PREFIX) {
            return Ok(());
        }
        let alias = format!("{PREFIX}{name}");
        if !self.constants.contains_key(alias.as_str()) {
            self.aliases
                .entry(alias.clone())
                .or_insert_with(|| ConstDecl {
                    is_pub: false,
                    crate_name: c.crate_name.clone(),
                    name: alias.clone(),
                    ty: c.ty.clone(),
                    value: Expr {
                        kind: ExprKind::Var(c.name.clone()),
                        span: c.span,
                    },
                    span: c.span,
                });
        }
        *name = alias;
        Ok(())
    }

    fn expr(&mut self, expr: &mut Expr, locals: Option<&Scope>) -> Result<(), String> {
        let mut stack = vec![expr];
        while let Some(e) = stack.pop() {
            if locals.is_some() {
                self.cost.add(Cost {
                    fields: 0,
                    nodes: 1,
                });
            }
            match &mut e.kind {
                ExprKind::Quantifier {
                    binder,
                    lower,
                    upper,
                    body,
                    ..
                } => {
                    self.expr(lower, locals)?;
                    self.expr(upper, locals)?;
                    let mut scope = locals.cloned();
                    if let Some(scope) = &mut scope {
                        scope.insert(binder.clone());
                    }
                    self.expr(body, scope.as_ref())?;
                }
                ExprKind::Closure(closure) => {
                    let mut scope = locals.cloned();
                    if let Some(scope) = &mut scope {
                        scope.extend(closure.params.iter().map(|p| p.name.clone()));
                    }
                    match &mut closure.body {
                        ClosureBody::Expr(body) => self.expr(body, scope.as_ref())?,
                        ClosureBody::Block(body) => self.stmts(body, scope.as_ref())?,
                    }
                }
                ExprKind::Var(name) => {
                    if locals.is_some_and(|scope| !scope.contains(name)) {
                        self.bind(name, e.span)?;
                    }
                }
                ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                    stack.push(r);
                    stack.push(l);
                }
                ExprKind::UnOp(_, x)
                | ExprKind::Cast(x, _)
                | ExprKind::FieldAccess(x, _)
                | ExprKind::Try(x)
                | ExprKind::ArrayRepeat(x, _) => stack.push(x),
                ExprKind::ArrayRepeatConst(x, n) => {
                    if locals.is_some() {
                        self.bind(n, e.span)?;
                    }
                    stack.push(x);
                }
                ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => stack.extend(args),
                ExprKind::MethodCall { receiver, args, .. } => {
                    stack.push(receiver);
                    stack.extend(args);
                }
                ExprKind::StructLit { name, fields, .. } => {
                    let omitted = self.omitted(name, fields);
                    let mut literal = Cost::default();
                    let mut expanded = Cost::default();
                    let mut materialized = Control::default();
                    for (field, id) in omitted {
                        if matches!(self.values[id], DefaultValue::Visiting) || self.depth >= 128 {
                            return Err(format!("line {}:{}: recursive or excessively nested struct default `{name}.{field}`", e.span.line, e.span.col));
                        }
                        self.resolve(id)?;
                        let DefaultValue::Resolved {
                            expr,
                            control,
                            cost,
                        } = &self.values[id]
                        else {
                            unreachable!()
                        };
                        literal.add(Cost {
                            fields: 1,
                            nodes: 0,
                        });
                        literal.add(*cost);
                        if !control.present {
                            continue;
                        }
                        expanded.add(Cost {
                            fields: 1,
                            nodes: 0,
                        });
                        expanded.add(*cost);
                        materialized.join(*control);
                        if self.expand {
                            fields.push((field.to_owned(), expr.clone()));
                        }
                    }
                    if locals.is_some() {
                        self.cost.add(literal);
                    } else if !self.expand {
                        self.cost.add(expanded);
                        if literal.fields > MAX_EXPANSIONS || self.cost.over_budget() {
                            return Err(format!(
                                "line {}:{}: struct literal `{name}` expands to too many nested struct defaults (at most {MAX_EXPANSIONS} default values and {MAX_NODES} expression nodes); set its defaulted fields explicitly or flatten the nested defaults",
                                e.span.line, e.span.col
                            ));
                        }
                        if materialized.present {
                            materialized.join(Control::steps(LITERAL_STEPS));
                        }
                        self.control.join(materialized);
                        if self.control_work.saturating_add(self.control.work()) > MAX_CONTROL_WORK
                        {
                            return Err(format!(
                                "line {}:{}: struct literal `{name}` expands to too much control flow from nested struct defaults (at most {MAX_CONTROL_STEPS} control-flow steps in one function, fewer when several functions share the budget); set its defaulted fields explicitly or flatten the nested defaults",
                                e.span.line, e.span.col
                            ));
                        }
                    }
                    stack.extend(fields.iter_mut().map(|(_, v)| v));
                }
                ExprKind::EnumVariant { payload, .. } => stack.extend(payload.as_deref_mut()),
                ExprKind::IfExpr {
                    cond,
                    then_body,
                    else_body,
                } => {
                    stack.push(cond);
                    self.stmts(then_body, locals)?;
                    self.stmts(else_body, locals)?;
                }
                ExprKind::MatchExpr { scrutinee, arms } => {
                    stack.push(scrutinee);
                    self.arms(arms, locals)?;
                }
                ExprKind::Int(_)
                | ExprKind::SpecInt(_)
                | ExprKind::RefSubject(_)
                | ExprKind::Float(_)
                | ExprKind::Str(_)
                | ExprKind::Bool(_)
                | ExprKind::Unit
                | ExprKind::NewResource { .. } => {}
            }
        }
        Ok(())
    }

    fn arms(&mut self, arms: &mut [MatchArm], locals: Option<&Scope>) -> Result<(), String> {
        for arm in arms {
            if let Some(pattern) = &mut arm.pattern {
                self.expr(pattern, locals)?;
            }
            let mut scope = locals.cloned();
            if let (Some(scope), Some(binding)) = (&mut scope, &arm.binding) {
                scope.insert(binding.clone());
            }
            self.stmts(&mut arm.body, scope.as_ref())?;
        }
        Ok(())
    }

    fn stmts(&mut self, stmts: &mut [Stmt], locals: Option<&Scope>) -> Result<(), String> {
        let mut scope = locals.cloned();
        for stmt in stmts {
            let locals = scope.as_ref();
            let target = match &stmt.kind {
                StmtKind::Assign { name, .. }
                | StmtKind::FieldAssign { target: name, .. }
                | StmtKind::IndexAssign { array: name, .. }
                | StmtKind::Transition { var: name, .. }
                | StmtKind::Consume { var: name } => Some(name.as_str()),
                StmtKind::PlaceAssign { target, .. } => crate::surface::place_root_name(target),
                _ => None,
            };
            if let Some(name) = target.filter(|n| locals.is_some_and(|s| !s.contains(*n))) {
                return Err(format!(
                    "line {}:{}: struct default cannot modify nonlocal `{name}`",
                    stmt.span.line, stmt.span.col
                ));
            }
            match &mut stmt.kind {
                StmtKind::GhostLet { value, .. }
                | StmtKind::Let { value, .. }
                | StmtKind::Expr(value)
                | StmtKind::Return(value) => self.expr(value, locals)?,
                StmtKind::LetMatch {
                    scrutinee, arms, ..
                }
                | StmtKind::Match { scrutinee, arms } => {
                    self.expr(scrutinee, locals)?;
                    self.arms(arms, locals)?;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.expr(cond, locals)?;
                    self.stmts(then_body, locals)?;
                    self.stmts(else_body, locals)?;
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    self.stmts(test_prefix, locals)?;
                    self.expr(cond, locals)?;
                    for e in invariants.iter_mut().chain(decreases) {
                        self.expr(e, locals)?;
                    }
                    self.stmts(body, locals)?;
                }
                StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
                    self.expr(value, locals)?
                }
                StmtKind::PlaceAssign { target, value }
                | StmtKind::IndexAssign {
                    index: target,
                    value,
                    ..
                } => {
                    self.expr(target, locals)?;
                    self.expr(value, locals)?;
                }
                StmtKind::Transition { .. }
                | StmtKind::Consume { .. }
                | StmtKind::Break
                | StmtKind::Continue => {}
            }
            if let StmtKind::GhostLet {
                name,
                update: false,
                ..
            } = &stmt.kind
            {
                if let Some(s) = &mut scope {
                    s.insert(name.clone());
                }
            } else if let StmtKind::Let {
                name, refinement, ..
            }
            | StmtKind::LetMatch {
                name, refinement, ..
            } = &mut stmt.kind
            {
                if let Some(r) = refinement {
                    let mut refined = scope.clone();
                    if let Some(s) = &mut refined {
                        s.insert(name.clone());
                        s.insert("v".into());
                    }
                    visit_refinement_mut(r, |term, kind| {
                        self.expr(
                            term,
                            match kind {
                                RefinementKind::Range => locals,
                                RefinementKind::Predicate => refined.as_ref(),
                            },
                        )
                    })?;
                }
                if let Some(s) = &mut scope {
                    s.insert(name.clone());
                }
            }
        }
        Ok(())
    }
}
