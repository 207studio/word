use super::*;

#[derive(Clone, Default)]
pub(super) struct Lifetime {
    pub active: bool,
    pub implicit: bool,
    pub retained: BTreeSet<(String, Vec<String>, bool)>,
    pub parents: Vec<usize>,
}

#[derive(Default)]
pub(super) struct Uses {
    events: HashMap<String, Vec<(usize, bool)>>,
    at: usize,
    depth: usize,
    exits: bool,
}

fn block_always_returns(body: &[Stmt]) -> bool {
    for stmt in body {
        match &stmt.kind {
            StmtKind::Return(_) => return true,
            StmtKind::If {
                then_body,
                else_body,
                ..
            } if !else_body.is_empty()
                && block_always_returns(then_body)
                && block_always_returns(else_body) =>
            {
                return true;
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. }
                if !arms.is_empty() && arms.iter().all(|a| block_always_returns(&a.body)) =>
            {
                return true;
            }
            StmtKind::Break | StmtKind::Continue => return false,
            _ => {}
        }
    }
    false
}

fn used_later(uses: &[Uses], depth: usize, name: &str, is_inout: bool) -> bool {
    for u in uses.iter().rev() {
        if u.depth <= depth {
            break;
        }
        if u.events.get(name).is_some_and(|events| {
            let next = events.partition_point(|(at, _)| *at < u.at);
            events.get(next).is_some_and(|(_, read)| is_inout || *read)
        }) {
            return true;
        }
        if u.exits {
            break;
        }
    }
    false
}

fn names<'a>(body: &'a [Stmt], value: Option<&'a Expr>, visit: impl FnMut(&'a str)) {
    walk(body, value, visit, |_| {});
}

pub(super) fn projected_bases(body: &[Stmt]) -> BTreeSet<Vec<String>> {
    let mut paths = BTreeSet::new();
    walk(
        body,
        None,
        |_| {},
        |e| {
            if let ExprKind::FieldAccess(base, _) = &e.kind {
                if let Some(path) = place_path(base) {
                    paths.insert(path);
                }
            }
        },
    );
    paths
}

pub(super) fn walk<'a>(
    body: &'a [Stmt],
    value: Option<&'a Expr>,
    mut visit: impl FnMut(&'a str),
    mut expression: impl FnMut(&'a Expr),
) {
    let mut statements: Vec<_> = body.iter().collect();
    let mut expressions: Vec<_> = value.into_iter().collect();
    loop {
        while let Some(expr) = expressions.pop() {
            expression(expr);
            match &expr.kind {
                ExprKind::Var(name) => visit(name),
                ExprKind::Call { callee, args, .. } => {
                    visit(callee);
                    expressions.extend(args);
                }
                ExprKind::Closure(c) => match &c.body {
                    ClosureBody::Expr(e) => expressions.push(e),
                    ClosureBody::Block(b) => statements.extend(b),
                },
                ExprKind::IfExpr {
                    cond,
                    then_body,
                    else_body,
                } => {
                    expressions.push(cond);
                    statements.extend(then_body.iter().chain(else_body));
                }
                ExprKind::MatchExpr { scrutinee, arms } => {
                    expressions.push(scrutinee);
                    expressions.extend(arms.iter().filter_map(|arm| arm.pattern.as_ref()));
                    statements.extend(arms.iter().flat_map(|arm| &arm.body));
                }
                _ => expressions.extend(children(expr)),
            }
        }
        let Some(stmt) = statements.pop() else { break };
        match &stmt.kind {
            StmtKind::Let {
                value, refinement, ..
            } => {
                expressions.push(value);
                expressions.extend(refinement);
            }
            StmtKind::GhostLet { value, .. } | StmtKind::Expr(value) | StmtKind::Return(value) => {
                expressions.push(value)
            }
            StmtKind::Assign { name, value }
            | StmtKind::FieldAssign {
                target: name,
                value,
                ..
            } => {
                visit(name);
                expressions.push(value);
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                ..
            } => {
                visit(array);
                expressions.extend([index, value]);
            }
            StmtKind::PlaceAssign { target, value } => expressions.extend([target, value]),
            StmtKind::Transition { var, .. } | StmtKind::Consume { var } => visit(var),
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                expressions.push(cond);
                statements.extend(then_body.iter().chain(else_body));
            }
            StmtKind::Match { scrutinee, arms }
            | StmtKind::LetMatch {
                scrutinee, arms, ..
            } => {
                expressions.push(scrutinee);
                if let StmtKind::LetMatch { refinement, .. } = &stmt.kind {
                    expressions.extend(refinement);
                }
                expressions.extend(arms.iter().filter_map(|arm| arm.pattern.as_ref()));
                statements.extend(arms.iter().flat_map(|arm| &arm.body));
            }
            StmtKind::While {
                test_prefix,
                cond,
                invariants,
                decreases,
                body,
            } => {
                statements.extend(test_prefix.iter().chain(body));
                expressions.push(cond);
                expressions.extend(invariants.iter().chain(decreases));
            }
            StmtKind::Break | StmtKind::Continue => {}
        }
    }
}

impl Pass<'_, '_> {
    pub(super) fn dependencies(&self, e: &Expr) -> Vec<usize> {
        let mut out = BTreeSet::new();
        names(&[], Some(e), |n| {
            if let Some(id) = self.binding_id(n) {
                out.insert(id);
            }
        });
        out.into_iter().collect()
    }

    pub(super) fn retain_sources(&mut self, e: &Expr) {
        let mut ids = self.dependencies(e);
        let mut seen = BTreeSet::new();
        while let Some(id) = ids.pop() {
            if !seen.insert(id) {
                continue;
            }
            let v = self.scopes.iter().flatten().nth(id).unwrap();
            ids.extend(&v.lifetime.parents);
            let name = v.name.clone();
            for loan in v.loans.clone() {
                ids.push(loan.root);
                let owner = self.scopes.iter_mut().flatten().nth(loan.root).unwrap();
                owner
                    .lifetime
                    .retained
                    .insert((name.clone(), loan.fields, loan.exclusive));
            }
        }
    }

    pub(super) fn stored(&mut self, value: &Expr, v: &Val, span: &Span) {
        self.no_escape(v, span);
        if v.ty
            .as_ref()
            .is_some_and(|ty| self.table.contains_slice_or_tp(&self.crate_name, ty, 0))
        {
            self.retain_sources(value);
        }
    }

    pub(super) fn link_sources(&mut self, parents: Vec<usize>) {
        self.scopes
            .last_mut()
            .unwrap()
            .last_mut()
            .unwrap()
            .lifetime
            .parents = parents;
    }

    fn refresh_loans(&mut self) {
        let mut live = BTreeSet::new();
        let mut id = self.scopes.iter().map(Vec::len).sum::<usize>();
        for (depth, scope) in self.scopes.iter_mut().enumerate().rev() {
            for v in scope.iter_mut().rev() {
                id -= 1;
                if v.loans.is_empty() && v.lifetime.parents.is_empty() {
                    continue;
                }
                let life = &mut v.lifetime;
                life.active = life.implicit
                    || v.binding.is_some()
                    || live.contains(&id)
                    || used_later(&self.uses, depth, &v.name, v.inout);
                if life.active {
                    live.extend(v.loans.iter().map(|loan| loan.root));
                    live.extend(&life.parents);
                }
            }
        }
    }

    pub(super) fn sequence(
        &mut self,
        body: &[Stmt],
        count: usize,
        parent: &HirPath,
        tail: Option<&Expr>,
    ) -> bool {
        let mut uses = Uses {
            depth: self.scopes.len(),
            exits: tail.is_none() && block_always_returns(&body[..count]),
            ..Uses::default()
        };
        for (i, stmt) in body.iter().enumerate() {
            let mut read = |name: &str| {
                uses.events
                    .entry(name.to_owned())
                    .or_default()
                    .push((i, true));
            };
            if let StmtKind::Assign { name, value } = &stmt.kind {
                names(&[], Some(value), &mut read);
                uses.events
                    .entry(name.clone())
                    .or_default()
                    .push((i, false));
            } else {
                names(std::slice::from_ref(stmt), None, read);
            }
        }
        if let Some(expr) = tail {
            names(&[], Some(expr), |name| {
                uses.events
                    .entry(name.to_owned())
                    .or_default()
                    .push((count, true));
            });
        }
        self.uses.push(uses);
        let diverges = body[..count].iter().enumerate().any(|(i, stmt)| {
            self.uses.last_mut().unwrap().at = i;
            self.refresh_loans();
            if matches!(
                stmt.kind,
                StmtKind::If { .. } | StmtKind::Match { .. } | StmtKind::LetMatch { .. }
            ) {
                self.uses.last_mut().unwrap().at += 1;
            }
            self.stmt(stmt, &parent.child(i))
        });
        if !diverges && (count < body.len() || tail.is_some()) {
            self.uses.last_mut().unwrap().at = count;
            self.refresh_loans();
        }
        self.uses.pop();
        diverges
    }
}
