use super::{error, escape, Callback, Check};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use word_ast::*;
use word_cap::items::{child_blocks, for_each_stmt_expr};
use word_own::{children, overlaps, Loan};

#[derive(Clone)]
pub(super) struct Local {
    name: String,
    pub(super) ownership: Ownership,
    pub(super) ty: Type,
    pub(super) moved: bool,
    pub(super) callback: Option<Callback>,
}

impl Local {
    pub(super) fn new(name: &str, ownership: Ownership, ty: &Type) -> Self {
        Self {
            name: name.to_owned(),
            ownership,
            ty: ty.clone(),
            moved: false,
            callback: None,
        }
    }
}

#[derive(Default, Clone)]
pub(super) struct Flow {
    pub(super) locals: Vec<Local>,
    pub(super) arguments: Vec<Loan>,
    conflicting_read: Option<usize>,
}

fn alias_error(span: Span, name: &str, closure: &str) -> String {
    let mut message = format!("E_CLOSURE_ALIAS: `{name}` aliases an active borrow");
    if !closure.is_empty() {
        message.push_str(&format!(" by closure `{closure}`"));
    }
    error(span, &message)
}

impl Flow {
    pub(super) fn find(&self, name: &str) -> Option<usize> {
        self.locals.iter().rposition(|l| l.name == name)
    }

    pub(super) fn callbacks(&self) -> impl Iterator<Item = &Callback> {
        self.locals.iter().filter_map(|l| l.callback.as_ref())
    }

    pub(super) fn push_callback(&mut self, name: &str, cb: Callback) -> usize {
        let i = self.locals.len();
        let mut local = Local::new(name, Ownership::Own, &Type::Infer);
        local.callback = Some(cb);
        self.locals.push(local);
        i
    }

    pub(super) fn check_linear(&self, mark: usize, span: Span) -> Result<(), String> {
        for local in &self.locals[mark..] {
            if local
                .callback
                .as_ref()
                .is_some_and(|cb| cb.env.needs_consumption())
            {
                return Err(error(
                    span,
                    "E_RESOURCE_LEAK: linear capture is not consumed on every path",
                ));
            }
        }
        Ok(())
    }

    pub(super) fn truncate(&mut self, mark: usize, span: Span) -> Result<(), String> {
        self.check_linear(mark, span)?;
        self.locals.truncate(mark);
        Ok(())
    }

    pub(super) fn read_place(
        &mut self,
        name: &str,
        fields: &[String],
        first_loan: usize,
        span: Span,
    ) -> Result<(), String> {
        if let Some(root) = self.find(name) {
            self.check_loans(
                root,
                fields,
                false,
                span,
                &BTreeMap::new(),
                &self.arguments[first_loan..],
            )
            .inspect_err(|_| self.conflicting_read = Some(root))?;
        }
        Ok(())
    }

    fn write_place(&self, name: &str, fields: &[String], span: Span) -> Result<(), String> {
        if let Some(root) = self.find(name) {
            self.access(root, fields, true, span)?;
        }
        Ok(())
    }

    pub(super) fn access(
        &self,
        root: usize,
        fields: &[String],
        write: bool,
        span: Span,
    ) -> Result<(), String> {
        self.check_loans(root, fields, write, span, &BTreeMap::new(), &self.arguments)
    }

    pub(super) fn check_loans(
        &self,
        root: usize,
        fields: &[String],
        write: bool,
        span: Span,
        reborrowed: &BTreeMap<usize, CallableKind>,
        arguments: &[Loan],
    ) -> Result<(), String> {
        let local = &self.locals[root];
        if local.callback.is_some() {
            return Err(escape(span));
        }
        if local.moved {
            return Err(error(span, "E_USE_AFTER_MOVE: value moved into a closure"));
        }
        if arguments.iter().any(|loan| {
            loan.root == root && (write || loan.exclusive) && overlaps(&loan.fields, fields)
        }) {
            return Err(alias_error(span, &local.name, ""));
        }
        for (i, slot) in self.locals.iter().enumerate() {
            let Some(cb) = &slot.callback else { continue };
            if reborrowed.contains_key(&i) {
                continue;
            }
            cb.env
                .access(root, fields, write)
                .map_err(|_| alias_error(span, &local.name, &slot.name))?;
        }
        Ok(())
    }

    pub(super) fn join(&mut self, other: &Self) {
        for (l, r) in self.locals.iter_mut().zip(&other.locals) {
            l.moved |= r.moved;
            if let (Some(a), Some(b)) = (&mut l.callback, &r.callback) {
                a.env.join(&b.env);
            }
        }
    }

    fn back_edge(&self, before: &Self, span: Span) -> Result<(), String> {
        for (l, r) in self.locals.iter().zip(&before.locals) {
            if l.moved && !r.moved {
                return Err(error(
                    span,
                    "E_USE_AFTER_MOVE: capture may move on a later iteration",
                ));
            }
            if let (Some(a), Some(b)) = (&l.callback, &r.callback) {
                a.env
                    .check_back_edge(&b.env)
                    .map_err(|msg| error(span, msg))?;
            }
        }
        Ok(())
    }
}

fn visit<'a>(
    stmts: &'a [Stmt],
    expr: Option<&'a Expr>,
    mut visitor: impl FnMut(&'a Expr) -> bool,
) -> Option<Span> {
    let mut pending = stmts.iter().collect::<Vec<_>>();
    let mut exprs = expr.into_iter().collect::<Vec<_>>();
    loop {
        while let Some(e) = exprs.pop() {
            if visitor(e) {
                return Some(e.span);
            }
            match &e.kind {
                ExprKind::Closure(c) => match &c.body {
                    ClosureBody::Block(body) => pending.extend(body),
                    ClosureBody::Expr(e) => exprs.push(e),
                },
                ExprKind::IfExpr {
                    cond,
                    then_body,
                    else_body,
                } => {
                    exprs.push(cond);
                    pending.extend(then_body.iter().chain(else_body));
                }
                ExprKind::MatchExpr { scrutinee, arms } => {
                    exprs.push(scrutinee);
                    pending.extend(arms.iter().flat_map(|a| &a.body));
                }
                _ => exprs.extend(children(e)),
            }
        }
        let s = pending.pop()?;
        pending.extend(child_blocks(s).into_iter().flatten());
        for_each_stmt_expr(s, &mut |e| exprs.push(e));
    }
}

pub(super) fn closure_site(stmts: &[Stmt], expr: Option<&Expr>) -> Option<Span> {
    visit(stmts, expr, |e| matches!(e.kind, ExprKind::Closure(_)))
}

pub(super) fn format_receiver(args: &[Expr]) -> bool {
    let [receiver, value] = args else {
        return false;
    };
    let ExprKind::Var(name) = &receiver.kind else {
        return false;
    };
    let ExprKind::MatchExpr { scrutinee, arms } = &value.kind else {
        return false;
    };
    if !name.starts_with("__format_") {
        return false;
    }
    match &scrutinee.kind {
        ExprKind::Bool(true) => matches!(arms.as_slice(), [arm] if arm.pattern.is_none()
            && matches!(arm.body.first().map(|s| &s.kind),
                Some(StmtKind::Let { name, .. }) if name == "$output_subject")),
        ExprKind::Var(subject) => subject.starts_with("$output_value_"),
        _ => false,
    }
}

fn visit_uses<'a>(stmts: &'a [Stmt], expr: Option<&'a Expr>, mut use_name: impl FnMut(&'a str)) {
    visit(stmts, expr, |e| {
        if let ExprKind::Var(n) | ExprKind::Call { callee: n, .. } = &e.kind {
            use_name(n);
        }
        false
    });
}

struct Liveness<'a> {
    stmts: &'a [Stmt],
    mark: usize,
    stmt: usize,
    last: HashMap<&'a str, (usize, usize)>,
}

impl<'a> Liveness<'a> {
    fn next_receiver(&self, state: &Flow, lhs: &Expr, rhs: &Expr) -> Option<usize> {
        let ExprKind::Call { callee, .. } = &rhs.kind else {
            return None;
        };
        if self.last.get(callee.as_str()) != Some(&(self.stmt, 1)) {
            return None;
        }
        let i = state.find(callee)?;
        if i < self.mark || state.locals[i].callback.as_ref()?.sig.kind != CallableKind::FnMut {
            return None;
        }
        visit(&[], Some(lhs), |e| {
            !matches!(
                e.kind,
                ExprKind::Var(_)
                    | ExprKind::Int(_)
                    | ExprKind::Bool(_)
                    | ExprKind::BinOp(..)
                    | ExprKind::UnOp(..)
            )
        })
        .is_none()
        .then_some(i)
    }

    fn new(mark: usize, stmts: &'a [Stmt]) -> Self {
        let mut last = HashMap::new();
        for (i, stmt) in stmts.iter().enumerate().rev() {
            visit_uses(std::slice::from_ref(stmt), None, |name| {
                let (end, count) = last.entry(name).or_insert((i, 0));
                if *end == i {
                    *count += 1;
                }
            });
        }
        Self {
            stmts,
            mark,
            stmt: 0,
            last,
        }
    }

    fn conflicting_write(&self, state: &Flow) -> Option<String> {
        let root = state.conflicting_read?;
        let name = &state.locals[root].name;
        for local in &state.locals[self.mark..] {
            let Some(cb) = &local.callback else { continue };
            let Err(_) = cb.env.access(root, &[], false) else {
                continue;
            };
            let &(end, _) = self.last.get(local.name.as_str())?;
            for stmt in self.stmts.get(self.stmt + 1..end)? {
                match &stmt.kind {
                    StmtKind::Let { name: binding, .. }
                        if binding == name || binding == &local.name =>
                    {
                        break
                    }
                    StmtKind::Assign { name: target, .. } if target == name => {
                        return Some(alias_error(stmt.span, name, &local.name))
                    }
                    StmtKind::Return(_) | StmtKind::Continue | StmtKind::Break => break,
                    _ => {}
                }
            }
        }
        None
    }

    fn finish_operand(&mut self, expr: &Expr) {
        visit_uses(&[], Some(expr), |name| {
            if let Some((end, count)) = self.last.get_mut(name) {
                if *end == self.stmt {
                    *count -= 1;
                }
            }
        });
    }

    fn end_dead_loans(&self, state: &mut Flow) {
        let mut borrowed = BTreeSet::new();
        for (slot, local) in state.locals.iter_mut().enumerate().skip(self.mark).rev() {
            let Some(cb) = &mut local.callback else {
                continue;
            };
            if borrowed.contains(&slot)
                || self
                    .last
                    .get(local.name.as_str())
                    .is_some_and(|&(end, count)| end > self.stmt || (end == self.stmt && count > 0))
            {
                borrowed.extend(cb.env.borrowed_roots());
            } else {
                cb.env.end_loans();
            }
        }
    }
}

impl Check<'_, '_> {
    pub(super) fn block(&mut self, state: &mut Flow, stmts: &[Stmt]) -> Result<bool, String> {
        let mark = state.locals.len();
        let mut live = Liveness::new(mark, stmts);
        for (i, s) in stmts.iter().enumerate() {
            if !self.stmt(state, s, &mut live)? {
                visit(&stmts[i + 1..], None, |e| {
                    if matches!(e.kind, ExprKind::Closure(_)) {
                        self.plans.next();
                    }
                    false
                });
                return Ok(false);
            }
            live.stmt += 1;
            live.end_dead_loans(state);
        }
        state.truncate(mark, stmts.last().map_or(self.owner.span, |s| s.span))?;
        Ok(true)
    }

    pub(super) fn branches<'b>(
        &mut self,
        state: &mut Flow,
        branches: impl IntoIterator<Item = (Option<&'b str>, &'b [Stmt])>,
    ) -> Result<bool, String> {
        let mut survivor: Option<Flow> = None;
        for (binding, body) in branches {
            let mut branch = state.clone();
            if let Some(name) = binding {
                branch
                    .locals
                    .push(Local::new(name, Ownership::Own, &Type::Infer));
            }
            if self.block(&mut branch, body)? {
                branch.locals.truncate(state.locals.len());
                if let Some(prev) = &mut survivor {
                    prev.join(&branch)
                } else {
                    survivor = Some(branch)
                }
            }
        }
        if let Some(flow) = survivor {
            *state = flow;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn sequenced_expr(
        &mut self,
        state: &mut Flow,
        expr: &Expr,
        live: &mut Liveness<'_>,
    ) -> Result<(), String> {
        if let ExprKind::BinOp(BinOp::And | BinOp::Or, lhs, rhs) = &expr.kind {
            if let Some(i) = live.next_receiver(state, lhs, rhs) {
                let mut reading = state.clone();
                reading.locals[i].callback.as_mut().unwrap().env.end_loans();
                self.expr(&mut reading, lhs)?;
                live.finish_operand(lhs);
            } else {
                self.sequenced_expr(state, lhs, live)?;
            }
            live.end_dead_loans(state);
            let skipped = state.clone();
            self.sequenced_expr(state, rhs, live)
                .map_err(|err| live.conflicting_write(state).unwrap_or(err))?;
            state.join(&skipped);
        } else {
            self.expr(state, expr)?;
            live.finish_operand(expr);
        }
        Ok(())
    }

    fn stmt(
        &mut self,
        state: &mut Flow,
        stmt: &Stmt,
        live: &mut Liveness<'_>,
    ) -> Result<bool, String> {
        let span = stmt.span;
        match &stmt.kind {
            StmtKind::GhostLet {
                name,
                ty,
                value,
                update,
            } => {
                self.expr(state, value)?;
                if !update {
                    state.locals.push(Local::new(name, Ownership::Copy, ty));
                }
            }
            StmtKind::Let {
                name,
                ownership,
                ty,
                value,
                ..
            } => {
                if let ExprKind::Closure(c) = &value.kind {
                    let cb = self.closure(state, c)?;
                    state.push_callback(name, cb);
                } else {
                    self.sequenced_expr(state, value, live)?;
                    state.locals.push(Local::new(name, *ownership, ty));
                }
            }
            StmtKind::Assign { name, value } => {
                self.sequenced_expr(state, value, live)?;
                if let Some(root) = state.find(name) {
                    state.locals[root].moved = false;
                }
                state.write_place(name, &[], span)?;
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                self.sequenced_expr(state, value, live)?;
                state.write_place(target, fields, span)?;
            }
            StmtKind::PlaceAssign { target, value } => {
                self.expr(state, target)?;
                self.sequenced_expr(state, value, live)?;
                if let Some(root) = crate::summary::place_root_var(target) {
                    state.write_place(root, &[], span)?;
                }
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                self.expr(state, index)?;
                self.sequenced_expr(state, value, live)?;
                state.write_place(array, &[], span)?;
            }
            StmtKind::Transition { var, .. } | StmtKind::Consume { var } => {
                state.write_place(var, &[], span)?
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.sequenced_expr(state, cond, live)?;
                live.end_dead_loans(state);
                return self.branches(
                    state,
                    [(None, then_body.as_slice()), (None, else_body.as_slice())],
                );
            }
            StmtKind::LetMatch {
                scrutinee, arms, ..
            }
            | StmtKind::Match { scrutinee, arms } => {
                self.sequenced_expr(state, scrutinee, live)?;
                if !self.branches(
                    state,
                    arms.iter()
                        .map(|a| (a.binding.as_deref(), a.body.as_slice())),
                )? {
                    return Ok(false);
                }
                if let StmtKind::LetMatch {
                    name,
                    ownership,
                    ty,
                    ..
                } = &stmt.kind
                {
                    state.locals.push(Local::new(name, *ownership, ty));
                }
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                let outer = std::mem::take(&mut self.breaks);
                let outer_continues = std::mem::take(&mut self.continues);
                let before = state.clone();
                self.block(state, test_prefix)?;
                if body
                    .last()
                    .is_some_and(|s| matches!(s.kind, StmtKind::Return(_) | StmtKind::Break))
                    && body.iter().all(|s| {
                        child_blocks(s).is_empty() && !matches!(s.kind, StmtKind::Continue)
                    })
                {
                    self.sequenced_expr(state, cond, live)?;
                    live.end_dead_loans(state);
                } else {
                    self.expr(state, cond)?;
                }
                let mut iteration = state.clone();
                if self.block(&mut iteration, body)? {
                    iteration.back_edge(&before, span)?;
                    state.join(&iteration);
                }
                for mut edge in std::mem::replace(&mut self.continues, outer_continues) {
                    edge.truncate(before.locals.len(), span)?;
                    edge.back_edge(&before, span)?;
                    state.join(&edge);
                }
                for mut branch in std::mem::replace(&mut self.breaks, outer) {
                    branch.truncate(state.locals.len(), span)?;
                    state.join(&branch);
                }
            }
            StmtKind::Continue => {
                self.continues.push(state.clone());
                return Ok(false);
            }
            StmtKind::Break => {
                self.breaks.push(state.clone());
                return Ok(false);
            }
            StmtKind::Return(value) => {
                self.sequenced_expr(state, value, live)?;
                state.check_linear(0, span)?;
                self.exits.push(state.clone());
                return Ok(false);
            }
            StmtKind::Expr(e) => self.sequenced_expr(state, e, live)?,
        }
        Ok(true)
    }
}
