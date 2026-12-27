use super::domain::{merge, Interval, Number, State};
use super::*;
use word_own::HirPath;

enum Node<'a> {
    Back,
    Exit,
    Stop,
    Test(&'a Expr, usize, usize),
    Fork(Vec<usize>, BTreeSet<String>),
    Effect(&'a Stmt, HirPath, usize),
    Loop(Box<Graph<'a>>, usize),
}

pub(super) struct Graph<'a> {
    nodes: Vec<Node<'a>>,
    first: usize,
    guards: Vec<(&'a Expr, bool)>,
    writes: BTreeSet<String>,
}

const BACK: usize = 0;
const EXIT: usize = 1;
const STOP: usize = 2;

pub(super) struct Flow {
    pub head: State,
    pub back: Option<State>,
    pub exit: Option<State>,
    pub steps: Vec<BTreeMap<String, domain::Form>>,
}

impl<'a> Graph<'a> {
    pub fn new(
        g: &Generator<'_, '_, '_>,
        cond: &'a Expr,
        body: &'a [Stmt],
        path: &HirPath,
    ) -> Self {
        let mut graph = Self {
            nodes: vec![Node::Back, Node::Exit, Node::Stop],
            first: BACK,
            guards: vec![(cond, true)],
            writes: BTreeSet::new(),
        };
        g.cx.collect_assigned_vars_deep(g.f, body, Some(&path.child(1)), &mut graph.writes);
        let start = graph.block(g, body, &path.child(1), BACK);
        graph.first = graph.push(Node::Test(cond, start, EXIT));
        let mut repeats = vec![true, false, false];
        for node in &graph.nodes[3..graph.first] {
            let reaches = match node {
                Node::Test(test, yes, no) => {
                    if repeats[*yes] != repeats[*no] {
                        graph.guards.push((test, repeats[*yes]));
                    }
                    repeats[*yes] || repeats[*no]
                }
                Node::Fork(arms, _) => arms.iter().any(|&i| repeats[i]),
                Node::Effect(_, _, next) | Node::Loop(_, next) => repeats[*next],
                _ => false,
            };
            repeats.push(reaches);
        }
        graph
    }

    fn push(&mut self, node: Node<'a>) -> usize {
        let id = self.nodes.len();
        self.nodes.push(node);
        id
    }

    fn block(
        &mut self,
        g: &Generator<'_, '_, '_>,
        body: &'a [Stmt],
        parent: &HirPath,
        mut next: usize,
    ) -> usize {
        for (i, stmt) in body.iter().enumerate().rev() {
            let path = parent.child(i);
            let effects = |e: &Expr| {
                let mut writes = BTreeSet::new();
                g.cx.collect_expr_mutated_structs(g.f, e, g.cx.facts.root_expr(&path), &mut writes);
                writes
            };
            next = match &stmt.kind {
                StmtKind::Break => EXIT,
                StmtKind::Continue => BACK,
                StmtKind::Return(_) => STOP,
                StmtKind::Expr(e) if effects(e).is_empty() => next,
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let yes = self.block(g, then_body, &path.child(0), next);
                    let no = self.block(g, else_body, &path.child(1), next);
                    let writes = effects(cond);
                    if writes.is_empty() {
                        self.push(Node::Test(cond, yes, no))
                    } else {
                        self.push(Node::Fork(vec![yes, no], writes))
                    }
                }
                StmtKind::Match { arms, scrutinee }
                | StmtKind::LetMatch {
                    arms, scrutinee, ..
                } => {
                    let edges = arms
                        .iter()
                        .enumerate()
                        .map(|(i, a)| self.block(g, &a.body, &path.child(i), next))
                        .collect();
                    self.push(Node::Fork(edges, effects(scrutinee)))
                }
                StmtKind::While {
                    cond,
                    body,
                    test_prefix,
                    ..
                } if test_prefix.is_empty() && effects(cond).is_empty() => {
                    let graph = Self::new(g, cond, body, &path);
                    self.push(Node::Loop(Box::new(graph), next))
                }
                _ => self.push(Node::Effect(stmt, path, next)),
            };
        }
        next
    }

    pub fn bind(&self, g: &mut Generator<'_, '_, '_>) {
        for node in &self.nodes {
            let root = match node {
                Node::Test(e, ..) => e,
                Node::Effect(stmt, ..) => match &stmt.kind {
                    StmtKind::Let { value, .. }
                    | StmtKind::GhostLet { value, .. }
                    | StmtKind::Assign { value, .. }
                    | StmtKind::FieldAssign { value, .. }
                    | StmtKind::Expr(value) => value,
                    _ => continue,
                },
                Node::Loop(inner, _) => {
                    inner.bind(g);
                    continue;
                }
                _ => continue,
            };
            let mut work = vec![root];
            while let Some(expr) = work.pop() {
                if matches!(
                    expr.kind,
                    ExprKind::Var(_) | ExprKind::FieldAccess(..) | ExprKind::Call { .. }
                ) {
                    g.value(expr);
                }
                work.extend(crate::own::children(expr));
            }
        }
    }

    pub fn guards(&self) -> impl Iterator<Item = (&Expr, bool)> {
        self.guards.iter().copied()
    }

    fn iteration(&self, g: &Generator<'_, '_, '_>, head: &State, fuel: &mut usize) -> Option<Flow> {
        let mut slots = vec![None; self.nodes.len()];
        slots[self.first] = Some(head.clone());
        let mut work = BTreeSet::from([self.first]);
        let mut edge = 0;
        let mut steps = Vec::new();
        while let Some(id) = work.pop_last() {
            *fuel = fuel.checked_sub(1)?;
            let mut state = slots[id].take()?;
            let mut send = |to, next: State| {
                edge += 1;
                if matches!(to, BACK | EXIT) && id != self.first && steps.len() < ATOMS {
                    steps.push(
                        head.keys()
                            .filter_map(|key| {
                                if !transfer::affected(&self.writes, key) {
                                    return None;
                                }
                                let step = next
                                    .get(key)?
                                    .exact_form()?
                                    .checked_sub(&domain::origin(key))?;
                                Some((key.clone(), step))
                            })
                            .collect(),
                    );
                }
                if to != STOP && merge(&mut slots[to], next, edge) && to > STOP {
                    work.insert(to);
                }
            };
            match &self.nodes[id] {
                Node::Test(test, yes, no) => {
                    for (to, taken) in [(*yes, true), (*no, false)] {
                        let mut branch = state.clone();
                        if g.refine(&mut branch, test, taken) {
                            send(to, branch);
                        }
                    }
                }
                Node::Fork(edges, writes) => {
                    domain::forget(&mut state, writes);
                    for &to in edges {
                        send(to, state.clone());
                    }
                }
                Node::Effect(stmt, path, next) => {
                    g.transfer(&mut state, stmt, path);
                    send(*next, state);
                }
                Node::Loop(inner, next) => {
                    let flow = inner.solve(g, &state, fuel)?;
                    if let Some(out) = flow.summary(&state) {
                        send(*next, out);
                    }
                }
                _ => return None,
            }
        }
        Some(Flow {
            head: head.clone(),
            back: slots[BACK].take(),
            exit: slots[EXIT].take(),
            steps,
        })
    }

    pub fn solve(
        &self,
        g: &Generator<'_, '_, '_>,
        entry: &State,
        fuel: &mut usize,
    ) -> Option<Flow> {
        let mut head = entry.clone();
        for (key, n) in &mut head {
            if super::transfer::affected(&self.writes, key) || n.range.exact().is_none() {
                *n = Number::symbol(key, n.range);
            }
        }
        let mut narrowing = false;
        loop {
            let flow = self.iteration(g, &head, fuel)?;
            let Some(back) = &flow.back else {
                return Some(flow);
            };
            let mut changed = false;
            for (key, n) in &mut head {
                let incoming = entry[key]
                    .range
                    .join(back.get(key).map_or(Interval::TOP, |v| v.range));
                let next = if narrowing {
                    n.range.narrow(incoming)
                } else if n.range == entry[key].range {
                    incoming
                } else {
                    n.range.widen(incoming)
                };
                changed |= n.range != next;
                n.range = next;
            }
            if changed {
                continue;
            }
            let needs_narrowing = !narrowing
                && head
                    .values()
                    .any(|n| n.range.0 == i128::MIN || n.range.1 == i128::MAX);
            narrowing = true;
            if needs_narrowing {
                continue;
            }
            for (key, delta) in flow.changes() {
                let (Some(start), Some(step)) = (entry[&key].range.exact(), delta.exact()) else {
                    continue;
                };
                let range = &mut head.get_mut(&key)?.range;
                if let Some(aligned) = range.aligned(start, step) {
                    changed |= *range != aligned;
                    *range = aligned;
                }
            }
            if !changed {
                return Some(flow);
            }
        }
    }
}

impl Flow {
    pub fn changes(&self) -> BTreeMap<String, Interval> {
        let mut changes = BTreeMap::new();
        if let Some(back) = &self.back {
            for (key, value) in back {
                if self.head.contains_key(key)
                    && value.linear.terms().get(&domain::Axis::Head(key.clone())) == Some(&1)
                {
                    changes.insert(key.clone(), value.delta(key, &self.head));
                }
            }
        }
        changes
    }

    fn summary(&self, entry: &State) -> Option<State> {
        let exit = self.exit.as_ref()?;
        let changes = self.changes();
        let trips = changes
            .iter()
            .filter_map(|(name, delta)| {
                let stride = delta.exact().filter(|&k| k != 0)?;
                let last = exit.get(name)?;
                let start = entry.get(name)?.range.exact()?;
                let offset = last.delta(name, &self.head).exact()?;
                let base = start.checked_add(offset)?;
                let aligned = last.range.aligned(base, stride)?;
                let count = |end: i128| end.checked_sub(base)?.checked_div(stride);
                let a = count(aligned.0)?;
                let b = count(aligned.1)?;
                (a.max(b) >= 0).then_some(Interval(a.min(b).max(0), a.max(b)))
            })
            .min_by_key(|n| n.1 - n.0);
        let mut result = State::new();
        for (key, start) in entry {
            let Some(last) = exit.get(key) else { continue };
            let change = changes.get(key).copied().unwrap_or(Interval::TOP);
            let total = if self.back.is_none() || change.exact() == Some(0) {
                Interval::point(0)
            } else {
                trips.map_or(Interval::TOP, |n| change.scale(n.0).join(change.scale(n.1)))
            };
            let offset = last.delta(key, &self.head);
            let shift = total.add(offset);
            let mut value = if shift == Interval::TOP {
                Number::unknown(last.range)
            } else {
                start.add(&Number::unknown(shift))
            };
            if last.range != Interval::TOP {
                value.range = last.range;
            }
            result.insert(key.clone(), value);
        }
        Some(result)
    }
}
