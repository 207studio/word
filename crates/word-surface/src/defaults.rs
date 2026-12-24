use crate::surface::expr_has_control;
use std::collections::{BTreeMap, HashMap, HashSet};
use word_ast::ast::*;

const PREFIX: &str = "__default$";

enum DefaultValue {
    Pending(Expr),
    Visiting,
    Resolved { expr: Expr, control: bool },
}

#[derive(Default)]
struct Defaults<'a> {
    constants: HashMap<&'a str, &'a ConstDecl>,
    aliases: BTreeMap<String, ConstDecl>,
    fields: HashMap<&'a str, Vec<(&'a str, usize)>>,
    values: Vec<DefaultValue>,
    depth: usize,
    nested_control: bool,
    expansions: usize,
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
    if pass
        .values
        .iter()
        .any(|v| matches!(v, DefaultValue::Resolved { control: true, .. }))
    {
        for f in &mut program.functions {
            pass.stmts(&mut f.body, None)?;
        }
        for d in &mut program.drops {
            pass.stmts(&mut d.body, None)?;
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

impl Defaults<'_> {
    fn resolve(&mut self, id: usize) -> Result<(), String> {
        if matches!(self.values[id], DefaultValue::Resolved { .. }) {
            return Ok(());
        }
        let DefaultValue::Pending(mut expr) =
            std::mem::replace(&mut self.values[id], DefaultValue::Visiting)
        else {
            unreachable!()
        };
        let outer_control = std::mem::take(&mut self.nested_control);
        self.depth += 1;
        self.expr(&mut expr, Some(&Scope::new()))?;
        self.depth -= 1;
        let control = self.nested_control || expr_has_control(&expr);
        self.nested_control = outer_control;
        self.values[id] = DefaultValue::Resolved { expr, control };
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
            match &mut e.kind {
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
                    let defaults = self
                        .fields
                        .get(name.as_str())
                        .or_else(|| self.fields.get(name.rsplit("::").next()?));
                    if let Some(defaults) = defaults.cloned() {
                        for (field, id) in defaults {
                            if fields.iter().any(|(f, _)| f == field) {
                                continue;
                            }
                            if matches!(self.values[id], DefaultValue::Visiting)
                                || self.depth >= 128
                            {
                                return Err(format!("line {}:{}: recursive or excessively nested struct default `{name}.{field}`", e.span.line, e.span.col));
                            }
                            self.resolve(id)?;
                            if let DefaultValue::Resolved {
                                expr,
                                control: true,
                            } = &self.values[id]
                            {
                                if locals.is_some() {
                                    self.nested_control = true;
                                } else {
                                    self.expansions += 1;
                                    if self.expansions > 65536 {
                                        return Err(format!(
                                            "line {}:{}: too many nested struct default expansions",
                                            e.span.line, e.span.col
                                        ));
                                    }
                                    fields.push((field.to_owned(), expr.clone()));
                                }
                            }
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
            match &mut stmt.kind {
                StmtKind::Let { value, .. } | StmtKind::Expr(value) | StmtKind::Return(value) => {
                    self.expr(value, locals)?
                }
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
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    self.expr(cond, locals)?;
                    for e in invariants.iter_mut().chain(decreases) {
                        self.expr(e, locals)?;
                    }
                    self.stmts(body, locals)?;
                }
                StmtKind::Assign { name, .. }
                | StmtKind::FieldAssign { target: name, .. }
                | StmtKind::IndexAssign { array: name, .. }
                | StmtKind::Transition { var: name, .. }
                | StmtKind::Consume { var: name } => {
                    if locals.is_some_and(|s| !s.contains(name)) {
                        return Err(format!(
                            "line {}:{}: struct default cannot modify nonlocal `{name}`",
                            stmt.span.line, stmt.span.col
                        ));
                    }
                    if let StmtKind::IndexAssign { index, .. } = &mut stmt.kind {
                        self.expr(index, locals)?;
                    }
                    if let StmtKind::Assign { value, .. }
                    | StmtKind::FieldAssign { value, .. }
                    | StmtKind::IndexAssign { value, .. } = &mut stmt.kind
                    {
                        self.expr(value, locals)?;
                    }
                }
                StmtKind::Break => {}
            }
            if let StmtKind::Let {
                name, refinement, ..
            }
            | StmtKind::LetMatch {
                name, refinement, ..
            } = &mut stmt.kind
            {
                if let Some(s) = &mut scope {
                    s.insert(name.clone());
                }
                if let Some(r) = refinement {
                    let mut refined = scope.clone();
                    if let Some(s) = &mut refined {
                        s.insert("v".into());
                    }
                    self.expr(r, refined.as_ref())?;
                }
            }
        }
        Ok(())
    }
}
