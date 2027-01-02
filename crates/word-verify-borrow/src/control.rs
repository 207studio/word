use super::{
    assigned_names, conjuncts, diverges, holds_pointer, zero_test, BorrowReport, Exit, Flow, Loop,
    State, Val, CELL_LIMIT,
};
use crate::prov::{
    flatten, is_exact, is_zero, join_freed, portable, segments, single, split_deref, write, Freed,
    Mask, Origin, Origins, OutSlot, Outside, Paths, Placement, Slot, ANY_INDEX, FRESH_LIMIT,
    KILLED, ZERO,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;
use word_ast::ast::*;

#[derive(Clone, Copy)]
pub(super) enum Yield {
    Discard,
    Value,
    Return(Span),
}

impl<'t, 'a> Flow<'t, 'a> {
    pub(super) fn exit_check(&mut self, span: Span) {
        let dangling: Vec<Rc<str>> = self.st.vars[..self.signature.params.len()]
            .iter()
            .filter(|(_, v)| v.dangling(&self.st.released))
            .map(|(n, _)| n.clone())
            .collect();
        for n in dangling {
            self.diag(
                span,
                format!(
                    "use-after-free: parameter `{}` still borrows a freed buffer on return",
                    n
                ),
            );
        }
    }

    fn collect_transfers(&mut self, ty: &Type, paths: &Paths, transferred: &mut Origins) {
        if paths.is_empty() || !self.drop_releases(Some(ty)) {
            return;
        }
        let unit = match ty {
            Type::Struct(name) | Type::Enum(name) => {
                let key = self.cx.table.type_key(&self.crate_name, name);
                self.cx
                    .drops
                    .get(&key)
                    .and_then(|k| self.cx.placements.get(k))
            }
            _ => None,
        };
        if let Some(unit) = unit {
            for ((i, path), guards) in &unit.kills {
                if *i != 0
                    || guards
                        .iter()
                        .any(|(_, test)| is_zero(&self.project(paths, test, 0)))
                {
                    continue;
                }
                transferred.extend(flatten(&self.project(paths, path, 0)).into_keys());
            }
            return;
        }
        let mut parts = BTreeMap::<_, Paths>::new();
        for (path, slot) in paths {
            if let Some(&part) = segments(path).first() {
                parts
                    .entry(part)
                    .or_default()
                    .insert(path[part.len()..].into(), slot.clone());
            }
        }
        for (part, fields) in parts {
            self.collect_transfers(self.path_type(ty, part), &fields, transferred);
        }
    }

    fn live_allocations(&mut self) -> Origins {
        let mut reachable = Origins::new();
        for i in 0..self.st.vars.len() {
            let v = self.st.vars[i].1.clone();
            if v.owner {
                reachable.extend(v.ptr());
            } else if let Some(ty) = &v.ty {
                self.collect_transfers(ty, &v.prov, &mut reachable);
            }
        }
        reachable
    }

    pub(super) fn check_allocations(&mut self, ret: Option<&Val>, span: Span) {
        if self.st.pending.is_empty() && (ret.is_none() || self.st.live_allocs == 0) {
            return;
        }
        if !self.work.charge(
            span,
            "allocation escape analysis",
            self.st.vars.len() + self.st.cells.len() + self.st.pending.len(),
        ) {
            return;
        }
        let reachable = if let Some(value) = ret {
            let mut transferred = Origins::new();
            self.collect_transfers(&self.signature.ret_ty, &value.prov, &mut transferred);
            for (i, param) in self.signature.params.iter().enumerate() {
                if param.ownership == Ownership::Inout {
                    let slot = self.st.vars[i].1.clone();
                    self.collect_transfers(&param.ty, &slot.prov, &mut transferred);
                }
            }
            transferred
        } else {
            self.live_allocations()
        };
        let pending = self.st.pending.clone();
        for origin in pending.difference(&reachable) {
            let (at, _) = self.allocations[&origin.0];
            let event = if ret.is_some() {
                "return"
            } else {
                "assignment or scope exit"
            };
            self.report_diag(
                super::BorrowKind::MemoryLeak,
                at,
                format!(
                    "memory leak: allocation may be lost at {event} on line {}",
                    span.line
                ),
            );
            self.discharge([origin]);
        }
        if ret.is_some() && self.st.live_allocs > self.st.pending.len() {
            self.report_diag(
                super::BorrowKind::MemoryLeak,
                span,
                "memory leak: allocation may remain unreleased on return".into(),
            );
        }
    }

    pub(super) fn leave(&mut self, ret: Val, span: Span) {
        if !self.cx.track {
            self.check_allocations(Some(&ret), span);
            self.exit_check(span);
            return;
        }
        self.st.push("", Val { owns: false, ..ret });
        self.drop_from(0, span);
        if let Some(ty) = self.unit.clone() {
            self.drop_parts(&ty, span);
        }
        self.exit_check(span);
        let (_, value) = self.st.vars.pop().expect("return slot");
        self.check_allocations(Some(&value), span);
        if value.dangling(&self.st.released) {
            self.diag(
                span,
                "use-after-free: returned value borrows a buffer released before return".into(),
            );
        }
        let ret = value.prov.clone();
        let mut st = self.st.clone();
        st.vars.truncate(self.signature.params.len());
        self.exit = Some(match self.exit.take() {
            Some(prev) => Exit {
                ret: self.ids.join(&prev.ret, &prev.st.freed, &ret, &st.freed),
                st: prev.st.merge(st, &mut self.ids),
            },
            None => Exit { st, ret },
        });
    }

    pub(super) fn refine(&mut self, cond: &Expr, truth: bool) -> (bool, usize) {
        let mut parts = Vec::new();
        conjuncts(cond, &mut parts);
        if (!self.cx.track && self.st.pending.is_empty()) || (!truth && parts.len() > 1) {
            return (true, 0);
        }
        let mut pushed = 0;
        for part in parts {
            let Some((e, zero_when_true)) = zero_test(part) else {
                continue;
            };
            let Some((i, rel)) = self.located(e) else {
                continue;
            };
            let prov = self.st.vars[i].1.prov.clone();
            let tested = self.project(&prov, &rel, 0);
            if zero_when_true == truth {
                if is_exact(&rel) {
                    if let Some(o) = tested
                        .get("")
                        .filter(|s| s.len() == 1)
                        .and_then(|s| s.keys().next())
                    {
                        if self
                            .allocations
                            .get(&o.0)
                            .is_some_and(|(_, fallible)| *fallible)
                        {
                            self.discharge([o]);
                        } else if rel.is_empty()
                            && self.st.vars[i].1.owner
                            && self.st.pending.contains(o)
                        {
                            return (false, pushed);
                        }
                    }
                    write(&mut self.st.var(i).prov, &rel, &single(ZERO), true);
                }
            } else if is_zero(&tested) {
                return (false, pushed);
            } else if let Some(slot) = tested.get("").filter(|s| s.len() == 1) {
                if let Some((p, path)) = slot.keys().next().and_then(|o| self.ids.entry(*o)) {
                    self.guards.push((p, portable(path)));
                    pushed += 1;
                }
            }
        }
        (true, pushed)
    }

    pub(super) fn branch(
        &mut self,
        cond: &Expr,
        truth: bool,
        condition: &Val,
        body: &[Stmt],
        span: Span,
        depth: usize,
    ) -> Option<State> {
        let (feasible, pushed) = self.refine(cond, truth);
        if feasible {
            self.end_test(depth, cond.span);
        }
        let kills = condition.counted.then(|| {
            (
                self.out.kills.clone(),
                self.out.multi_kills.clone(),
                self.log.len(),
                self.st.freed.clone(),
                self.st.cells.clone(),
                self.out.counted.clone(),
                self.out.balanced.clone(),
            )
        });
        let ended = feasible && !self.block(body, span);
        self.guards.truncate(self.guards.len() - pushed);
        if let Some((kills, multi_kills, mark, freed, cells, counted, balanced)) = kills {
            self.out.kills = kills;
            self.out.multi_kills = multi_kills;
            let guard = condition.counter.release(truth);
            let owner = guard.and_then(|((origin, _), _)| self.ids.entry(origin));
            let protected = |i: usize, path: &str| {
                owner.is_some_and(|(base, field)| {
                    base == i && path.strip_prefix(field).is_some_and(|p| p.starts_with('*'))
                })
            };
            self.out
                .counted
                .retain(|k| !protected(k.0, &k.1) || counted.contains(k));
            self.out
                .balanced
                .retain(|k| !protected(k.0, &k.1) || balanced.contains(k));
            for &o in &self.log[mark..] {
                if let Some((i, path)) = self.ids.entry(o) {
                    if let Some(delta @ ((_, offset), _)) =
                        guard.filter(|((origin, _), _)| *origin == o)
                    {
                        self.decrements.remove(&delta);
                        self.out.counted.insert((i, portable(path), offset));
                    } else if self.unit.is_some() && !protected(i, path) {
                        self.out.kills.entry((i, portable(path))).or_default();
                    }
                }
            }
            let killed: Origins = self.log[mark..]
                .iter()
                .flat_map(|o| self.ids.covered_by(*o))
                .collect();
            for (_, v) in &mut self.st.vars {
                if v.prov
                    .values()
                    .any(|s| s.keys().any(|o| killed.contains(o)))
                {
                    let revived = |s: &mut Slot| {
                        s.iter_mut()
                            .filter(|(o, _)| killed.contains(o))
                            .for_each(|(o, m)| *m = self.ids.killed(*o, &freed));
                    };
                    Rc::make_mut(v).prov.values_mut().for_each(revived);
                }
            }
            if let Some(((owner, _), _)) = guard {
                for (&holder, held) in Rc::make_mut(&mut self.st.cells) {
                    if holder != owner
                        && !self
                            .ids
                            .entry(holder)
                            .is_some_and(|(i, path)| protected(i, path))
                    {
                        continue;
                    }
                    for (key, slot) in held.iter_mut() {
                        for (&o, mask) in slot {
                            if killed.contains(&o)
                                && self
                                    .ids
                                    .entry(o)
                                    .is_some_and(|(i, path)| protected(i, path))
                            {
                                *mask = cells
                                    .get(&holder)
                                    .and_then(|p| p.get(key))
                                    .and_then(|s| s.get(&o))
                                    .copied()
                                    .unwrap_or(0)
                                    | self.ids.killed(o, &freed);
                            }
                        }
                    }
                }
            }
            self.st.freed = freed;
        }
        ended.then(|| self.st.clone())
    }

    pub(super) fn if_value(
        &mut self,
        cond: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        value: Yield,
    ) -> Val {
        self.eval(cond);
        let pre = self.st.clone();
        let mut ends = Vec::new();
        let mut result = None;
        let mut freed = Rc::new(Freed::new());
        for (truth, body) in [(true, then_body), (false, else_body)] {
            self.st = pre.clone();
            let (feasible, pushed) = self.refine(cond, truth);
            if feasible {
                ends.extend(self.yielding(
                    body,
                    value,
                    pre.vars.len(),
                    cond.span,
                    &mut result,
                    &mut freed,
                ));
            }
            self.guards.truncate(self.guards.len() - pushed);
        }
        self.st = self.join(ends).unwrap_or(pre);
        result.unwrap_or_default()
    }

    fn return_value(&mut self, value: &Expr, span: Span) {
        if !self.projection && (self.cx.track || !self.st.pending.is_empty()) {
            if let ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } = &value.kind
            {
                self.if_value(cond, then_body, else_body, Yield::Return(span));
                return;
            }
        }
        let v = if self.projection {
            self.eval(value)
        } else {
            self.consume(value)
        };
        self.leave(v, span);
    }

    fn yielding(
        &mut self,
        body: &[Stmt],
        value: Yield,
        outer: usize,
        span: Span,
        result: &mut Option<Val>,
        freed: &mut Rc<Freed>,
    ) -> Option<State> {
        let tail = match body.last() {
            Some(Stmt {
                kind: StmtKind::Expr(t),
                ..
            }) if !matches!(value, Yield::Discard) && !diverges(t) => Some(t),
            _ => None,
        };
        let end = body.last().map_or(span, |s| s.span);
        let body = if tail.is_some() {
            &body[..body.len() - 1]
        } else {
            body
        };
        let forwarded = match (value, tail) {
            (Yield::Return(span), Some(t)) if matches!(t.kind, ExprKind::Var(_)) => Some(Stmt {
                kind: StmtKind::Return(t.clone()),
                span,
            }),
            _ => None,
        };
        let diverged = self.statements_before(body, forwarded.as_ref());
        if !diverged {
            if let Yield::Return(span) = value {
                if let Some(t) = tail {
                    self.return_value(t, span);
                } else {
                    self.leave(Val::default(), span);
                }
                self.st.vars.truncate(outer);
                return None;
            }
            let got = tail.map(|t| self.consume(t));
            let held = self.st.vars.len();
            self.st.push(
                "",
                Val {
                    owns: false,
                    ..got.clone().unwrap_or_default()
                },
            );
            self.drop_from(outer, end);
            if let Some(v) = got {
                let v = Val {
                    prov: self.st.vars[held].1.prov.clone(),
                    borrow: self.st.vars[held].1.borrow.clone(),
                    ..v
                };
                *result = Some(match result.take() {
                    Some(r) => Val {
                        prov: self.ids.join(&r.prov, freed, &v.prov, &self.st.freed),
                        borrow: {
                            let mut loans = r.borrow;
                            crate::prov::join_slot(&mut loans, &v.borrow);
                            loans
                        },
                        roots: r.roots.union(&v.roots).cloned().collect(),
                        owner: r.owner && v.owner,
                        ty: r.ty.or(v.ty),
                        sweep: r.sweep | v.sweep,
                        counted: r.counted && v.counted,
                        temp: r.temp || v.temp,
                        ..Val::default()
                    },
                    None => v,
                });
                if freed.is_empty() {
                    *freed = self.st.freed.clone();
                } else if !Rc::ptr_eq(freed, &self.st.freed) {
                    join_freed(Rc::make_mut(freed), &self.st.freed);
                }
            }
            self.st.vars.truncate(outer);
            return Some(std::mem::take(&mut self.st));
        }
        None
    }

    pub(super) fn arms(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        value: Yield,
    ) -> (bool, Val) {
        let mut scr = self.eval(scrutinee);
        let decl = match &scr.ty {
            Some(Type::Enum(n) | Type::Generic { name: n, .. }) => {
                self.cx.table.enum_decl(&self.crate_name, n)
            }
            _ => None,
        };
        let outer = self.st.vars.len();
        let droppable = self.needs_drop(scr.ty.as_ref());
        let inout = arms.iter().any(|a| a.inout);
        let location = self.located(scrutinee);
        let mut source = location.clone();
        let take = !inout
            && droppable
            && (scr.temp
                || source
                    .as_ref()
                    .is_some_and(|(i, _)| self.st.vars[*i].1.owns))
            && decl.is_some_and(|d| self.cx.table.info.decl(&d.name).is_none());
        if take {
            source = None;
        }
        scr.owns = scr.temp && droppable;
        scr.temp = false;
        if scr.owns && !take {
            source = Some((outer, String::new()));
        }
        self.st.push("", scr.clone());
        if let [arm] = arms {
            if matches!(scrutinee.kind, ExprKind::Bool(_))
                && arm.pattern.is_none()
                && arm.binding.is_none()
                && matches!(value, Yield::Value)
            {
                let mut result = None;
                if let Some(state) = self.yielding(
                    &arm.body,
                    value,
                    outer,
                    scrutinee.span,
                    &mut result,
                    &mut Rc::default(),
                ) {
                    self.st = state;
                    return (false, result.unwrap_or_default());
                }
                self.st.vars.truncate(outer);
                return (true, Val::default());
            }
        }
        let pre = self.st.clone();
        let mut ends = Vec::new();
        let mut result: Option<Val> = None;
        let mut freed = Rc::new(Freed::new());
        let mut variants = BTreeSet::new();
        let mut wildcard = false;
        for arm in arms {
            self.st = pre.clone();
            if take && arm.pattern.is_some() {
                self.vacate(scrutinee);
            }
            let variant = match arm.pattern.as_ref().map(|p| &p.kind) {
                Some(ExprKind::EnumVariant { variant, .. }) => Some(variant.clone()),
                None => {
                    wildcard = true;
                    None
                }
                _ => None,
            };
            let field = format!("?{}", variant.as_deref().unwrap_or_default());
            if let (Some(decl), Some((root, path))) = (decl, &location) {
                for other in &decl.variants {
                    let excluded = match &variant {
                        Some(matched) => &other.name != matched,
                        None => arm.pattern.is_none() && variants.contains(&other.name),
                    };
                    if excluded && other.payload.is_some() {
                        let inactive = format!("{path}?{}", other.name);
                        if is_exact(&inactive) {
                            write(&mut self.st.var(*root).prov, &inactive, &Paths::new(), true);
                        }
                    }
                }
                self.st.write_back(*root);
            }
            if arm.binding.is_some() || (take && variant.is_some()) {
                let payload = decl.and_then(|d| {
                    d.variants
                        .iter()
                        .find(|x| Some(&x.name) == variant.as_ref())
                        .and_then(|x| x.payload.clone())
                });
                if take {
                    self.st.var(outer).owns = false;
                }
                if let Some(b) = &arm.binding {
                    self.renamed(b, None);
                }
                let prov = self.project(&scr.prov, &field, scr.sweep);
                let v = Val {
                    prov,
                    roots: scr.project_roots(&field),
                    borrow: scr.borrow.clone(),
                    owns: take && self.needs_drop(payload.as_ref()),
                    ty: payload,
                    sweep: scr.sweep,
                    source: source
                        .as_ref()
                        .map(|(i, path)| (*i, format!("{path}{field}"))),
                    replaces: arm.inout,
                    writeback: location
                        .as_ref()
                        .filter(|_| arm.inout)
                        .map(|(i, path)| (*i, format!("{path}{field}"))),
                    ..Val::default()
                };
                let v = self.filtered(v);
                self.st.push(arm.binding.as_deref().unwrap_or_default(), v);
            }
            variants.extend(variant);
            ends.extend(self.yielding(
                &arm.body,
                value,
                outer,
                scrutinee.span,
                &mut result,
                &mut freed,
            ));
        }
        if !wildcard && !decl.is_some_and(|d| d.variants.iter().all(|v| variants.contains(&v.name)))
        {
            self.st = pre.clone();
            self.drop_from(outer, scrutinee.span);
            self.st.vars.truncate(outer);
            ends.push(self.st.clone());
        }
        let result = result.unwrap_or_default();
        match self.join(ends) {
            Some(st) => {
                self.st = st;
                (false, result)
            }
            None => {
                self.st = pre;
                self.st.vars.truncate(outer);
                (true, result)
            }
        }
    }

    pub(super) fn join(&mut self, states: Vec<State>) -> Option<State> {
        let ids = &mut self.ids;
        states.into_iter().reduce(|a, b| a.merge(b, ids))
    }

    pub(super) fn retire(&mut self, bit: Mask) {
        let settle = |m: &mut Mask| {
            if *m & bit != 0 {
                *m = (*m & !bit) | KILLED;
            }
        };
        let stale = |p: &Paths| p.values().any(|s| s.values().any(|m| m & bit != 0));
        for (_, v) in &mut self.st.vars {
            if stale(&v.prov) {
                Rc::make_mut(v)
                    .prov
                    .values_mut()
                    .flat_map(BTreeMap::values_mut)
                    .for_each(settle);
            }
        }
        if self.st.cells.values().any(|cell| stale(cell)) {
            let cells = Rc::make_mut(&mut self.st.cells);
            cells
                .values_mut()
                .flat_map(|cell| cell.values_mut())
                .flat_map(BTreeMap::values_mut)
                .for_each(settle);
        }
        if self
            .st
            .freed
            .values()
            .flat_map(BTreeMap::values)
            .any(|m| m & bit != 0)
        {
            Rc::make_mut(&mut self.st.freed)
                .values_mut()
                .flat_map(BTreeMap::values_mut)
                .for_each(settle);
        }
    }

    fn end_test(&mut self, depth: usize, span: Span) {
        self.drop_from(depth, span);
        self.st.vars.truncate(depth);
    }

    fn looping(&mut self, s: &Stmt, test_prefix: &[Stmt], cond: &Expr, body: &[Stmt]) -> bool {
        let next = 1 << (1 + self.bits.len().min(62));
        let bit = *self.bits.entry(s).or_insert(next);
        self.retire(bit);
        let mut assigned = BTreeSet::new();
        assigned_names(test_prefix, &mut assigned);
        assigned_names(body, &mut assigned);
        let mut head = self.st.clone();
        if let Some(prev) = self.heads.remove(&(s as *const Stmt)) {
            if prev.vars.len() == head.vars.len() {
                head = head.merge(prev, &mut self.ids);
            }
        }
        let depth = head.vars.len();
        self.loops.push(Loop {
            bit,
            assigned,
            depth,
            breaks: Vec::new(),
            continues: Vec::new(),
        });
        loop {
            if !self
                .work
                .charge(s.span, "loop ownership fixed point", 1 + depth)
            {
                self.loops.pop();
                self.st = head;
                return true;
            }
            self.st = head.clone();
            let (exit, end) = if self.statements(test_prefix) {
                (None, None)
            } else {
                let condition = self.eval(cond);
                let entered = self.st.clone();
                self.refine_exit(cond);
                self.end_test(depth, cond.span);
                let exit = std::mem::replace(&mut self.st, entered);
                let end = self.branch(cond, true, &condition, body, cond.span, depth);
                (Some(exit), end)
            };
            let frame = self.loops.last_mut().expect("active loop");
            let mut next = frame
                .continues
                .drain(..)
                .chain(end)
                .fold(head.clone(), |a, b| a.merge(b, &mut self.ids));
            next.live_allocs = next.live_allocs.min(next.pending.len().max(2));
            if next == head {
                let breaks = std::mem::take(&mut frame.breaks);
                self.loops.pop();
                self.heads.insert(s, head);
                if let Some(exit) = self.join(exit.into_iter().chain(breaks).collect()) {
                    self.st = exit;
                    return false;
                }
                self.st.vars.truncate(depth);
                return true;
            }
            frame.breaks.clear();
            head = next;
        }
    }

    pub(super) fn refine_exit(&mut self, cond: &Expr) {
        let (_, pushed) = self.refine(cond, false);
        self.guards.truncate(self.guards.len() - pushed);
    }

    pub(super) fn stmt(&mut self, s: &Stmt, next: Option<&Stmt>) -> bool {
        if !self
            .work
            .charge(s.span, "ownership transfer", 1 + self.st.vars.len())
        {
            return true;
        }
        match &s.kind {
            StmtKind::GhostLet { .. } => false,
            StmtKind::Let {
                name,
                ty,
                value,
                ownership,
                ..
            } => {
                let mut ownership = match (&value.kind, ownership) {
                    (ExprKind::Call { callee, .. }, Ownership::Copy) => self
                        .cx
                        .table
                        .sig(&self.crate_name, callee)
                        .map_or(*ownership, |sig| sig.projection),
                    _ => *ownership,
                };
                if ownership == Ownership::Copy {
                    if let ExprKind::FieldAccess(base, _) = &value.kind {
                        if let ExprKind::Var(temp) = &base.kind {
                            if word_ast::ast::unpack_arity(temp).is_some() {
                                if let Some(idx) = self.st.find(temp) {
                                    let held = &self.st.vars[idx].1;
                                    if !held.owns {
                                        ownership = if held.replaces {
                                            Ownership::Inout
                                        } else {
                                            Ownership::View
                                        };
                                    }
                                }
                            }
                        }
                    }
                }
                let mut v = if matches!(ownership, Ownership::View | Ownership::Inout) {
                    self.eval(value)
                } else {
                    self.consume(value)
                };
                if ownership == Ownership::Inout {
                    v.writeback = self.located(value);
                }
                self.bind(name, ownership, ty, v);
                false
            }
            StmtKind::LetMatch {
                name,
                ty,
                scrutinee,
                arms,
                ownership,
                ..
            } => {
                let destination = match next {
                    Some(Stmt {
                        kind:
                            StmtKind::Return(Expr {
                                kind: ExprKind::Var(ret),
                                ..
                            }),
                        span,
                    }) if (self.cx.track || !self.st.pending.is_empty())
                        && !self.projection
                        && ret == name
                        && matches!(ownership, Ownership::Copy | Ownership::Own) =>
                    {
                        Yield::Return(*span)
                    }
                    _ => Yield::Value,
                };
                let (diverged, v) = self.arms(scrutinee, arms, destination);
                if !diverged {
                    self.bind(name, *ownership, ty, v);
                }
                diverged
            }
            StmtKind::Assign { name, value } => {
                let mut v = self.consume(value);
                if let Some(i) = self.st.find(name) {
                    let old = self.st.vars[i].1.clone();
                    if v.ty.is_none() || !holds_pointer(old.ty.as_ref()) {
                        v.ty = old.ty.clone();
                    }
                    if old.replaces {
                        if let Some(ty) = old.ty.clone() {
                            let held = self.st.vars.len();
                            self.st.push("", v);
                            self.drop_at(i, "", &ty, s.span, &format!("the old value of `{name}`"));
                            v = Val::clone(&self.st.vars[held].1);
                            self.st.vars.truncate(held);
                        }
                    }
                    let step = match &value.kind {
                        ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub), l, r) => {
                            match (&l.kind, &r.kind) {
                                (ExprKind::Var(n), ExprKind::Int(by)) if n == name => {
                                    Some(if *op == BinOp::Add {
                                        *by
                                    } else {
                                        by.wrapping_neg()
                                    })
                                }
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    self.renamed(name, step);
                    (v.owns, v.replaces, v.temp, v.source) =
                        (old.owns, old.replaces, false, old.source.clone());
                    v.writeback = old.writeback.clone();
                    let v = self.filtered(v);
                    let alias = (!matches!(old.ty, Some(Type::Slice(_)))
                        && !matches!(v.ty, Some(Type::Slice(_))))
                    .then_some("");
                    *self.st.var(i) = v.clone();
                    self.st.write_back(i);
                    if let Some(rel) = alias {
                        self.st.propagate_aliases(name, &v, Some(rel));
                    }
                    if old.owner {
                        self.check_allocations(None, s.span);
                    }
                }
                false
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                let v = self.consume(value);
                if let Some(i) = self.st.find(target) {
                    let rel: String = fields.iter().map(|f| format!(".{f}")).collect();
                    let ty = fields.iter().fold(self.st.vars[i].1.ty.clone(), |t, f| {
                        self.field_ty(t.as_ref(), f)
                    });
                    self.st.push("", v);
                    if let Some(ty) = ty.as_ref().filter(|_| self.st.vars[i].1.replaces) {
                        self.drop_at(
                            i,
                            &rel,
                            ty,
                            s.span,
                            &format!("the old value of `{target}{rel}`"),
                        );
                    }
                    let v = self
                        .st
                        .vars
                        .pop()
                        .map(|(_, v)| Val::clone(&v))
                        .unwrap_or_default();
                    let var = self.st.var(i);
                    var.borrows(&v);
                    var.write_roots(&rel, &v);
                    if holds_pointer(ty.as_ref()) {
                        write(&mut var.prov, &rel, &v.prov, true);
                    }
                    let alias = (!matches!(ty, Some(Type::Slice(_))) && holds_pointer(ty.as_ref()))
                        .then_some(rel.as_str());
                    self.st.write_back(i);
                    if let Some(path) = alias {
                        self.st.propagate_aliases(target, &v, Some(path));
                    }
                    self.renamed(target, None);
                }
                false
            }
            StmtKind::PlaceAssign { target, value } => {
                let old = self.place(target);
                let location = self.located(target);
                let v = self.consume(value);
                if let Some((i, rel)) = location {
                    let name = self.st.vars[i].0.clone();
                    if let Some(ty) = old
                        .ty
                        .as_ref()
                        .filter(|_| self.st.vars[i].1.replaces && old.sweep == 0)
                    {
                        self.drop_at(
                            i,
                            &rel,
                            ty,
                            s.span,
                            &format!("the old value of `{name}{rel}`"),
                        );
                    }
                    Rc::make_mut(&mut self.st.escaped).extend(v.borrow.keys().copied());
                    let var = self.st.var(i);
                    var.borrows(&v);
                    var.write_roots(&rel, &v);
                    if holds_pointer(old.ty.as_ref()) {
                        write(&mut var.prov, &rel, &v.prov, old.sweep == 0);
                    }
                    let alias = holds_pointer(old.ty.as_ref()).then_some(rel.as_str());
                    self.st.write_back(i);
                    self.st.propagate_aliases(&name, &v, alias);
                    self.renamed(&name, None);
                }
                false
            }
            StmtKind::IndexAssign {
                array,
                fields,
                index,
                value,
            } => {
                self.eval(index);
                let v = self.consume(value);
                if let Some(i) = self.st.find(array) {
                    let base_v = self.st.vars[i].1.clone();
                    self.check(
                        &base_v,
                        &Expr {
                            kind: ExprKind::Var(array.clone()),
                            span: s.span,
                        },
                    );
                    if matches!(base_v.ty, Some(Type::Slice(_)) | None) {
                        Rc::make_mut(&mut self.st.escaped).extend(v.borrow.keys().copied());
                    }
                    let (mut key, sweep) = self.index(index);
                    let elem = match &base_v.ty {
                        Some(Type::Array(t, _) | Type::NamedArray(t, _) | Type::Slice(t)) => {
                            Some((**t).clone())
                        }
                        _ => None,
                    };
                    let elem = fields
                        .iter()
                        .fold(elem, |ty, field| self.field_ty(ty.as_ref(), field));
                    let projection: String = fields.iter().map(|f| format!(".{f}")).collect();
                    key.push_str(&projection);
                    if let Some(ty) = elem.as_ref().filter(|_| base_v.replaces && sweep == 0) {
                        self.drop_at(
                            i,
                            &key,
                            ty,
                            s.span,
                            &format!(
                                "the old value of `{array}[{}]{projection}`",
                                index.to_source()
                            ),
                        );
                    }
                    let var = self.st.var(i);
                    var.borrows(&v);
                    var.embed_roots(&format!("{ANY_INDEX}{projection}"), &v);
                    if holds_pointer(elem.as_ref()) {
                        write(&mut var.prov, &key, &v.prov, true);
                    }
                    let alias =
                        holds_pointer(elem.as_ref()).then(|| format!("{ANY_INDEX}{projection}"));
                    self.st.write_back(i);
                    self.st.propagate_aliases(array, &v, alias.as_deref());
                }
                false
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                let condition = self.eval(cond);
                let pre = self.st.clone();
                let mut ends = Vec::new();
                for (truth, body) in [(true, then_body), (false, else_body)] {
                    self.st = pre.clone();
                    ends.extend(self.branch(cond, truth, &condition, body, s.span, pre.vars.len()));
                }
                if let Some(ret) = next.filter(|s| matches!(s.kind, StmtKind::Return(_))) {
                    if ends.len() == 2
                        && (!ends[0].pending.is_empty()
                            || !ends[1].pending.is_empty()
                            || ends[0]
                                .vars
                                .iter()
                                .zip(&ends[1].vars)
                                .any(|((_, a), (_, b))| a.owns && a.prov != b.prov))
                    {
                        for st in ends {
                            self.st = st;
                            self.stmt(ret, None);
                        }
                        return true;
                    }
                }
                match self.join(ends) {
                    Some(st) => {
                        self.st = st;
                        false
                    }
                    None => true,
                }
            }
            StmtKind::Match { scrutinee, arms } => self.arms(scrutinee, arms, Yield::Discard).0,
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => self.looping(s, test_prefix, cond, body),
            StmtKind::Break | StmtKind::Continue => {
                if let Some(depth) = self.loops.last().map(|frame| frame.depth) {
                    self.drop_from(depth, s.span);
                    let mut snap = self.st.clone();
                    snap.vars.truncate(depth);
                    let frame = self.loops.last_mut().expect("active loop");
                    if matches!(s.kind, StmtKind::Continue) {
                        frame.continues.push(snap);
                    } else {
                        frame.breaks.push(snap);
                    }
                }
                true
            }
            StmtKind::Return(value) => {
                self.return_value(value, s.span);
                true
            }
            StmtKind::Expr(x) => {
                let v = self.eval(x);
                if v.temp {
                    self.drop_value(v, s.span, "an unused value");
                }
                diverges(x)
            }
            StmtKind::Transition { .. } | StmtKind::Consume { .. } => false,
        }
    }

    pub(super) fn outside(
        &self,
        slot: &Slot,
        fresh: &mut BTreeMap<Origin, u32>,
        allow_deref: bool,
    ) -> OutSlot {
        let mut out = OutSlot::new();
        for (o, m) in slot {
            let from = match self.ids.entry(*o).map(|(i, path)| (i, portable(path))) {
                _ if *o == ZERO => Outside::Zero,
                Some(entry) if self.export_entry(&entry, allow_deref) => {
                    Outside::Entry(entry.0, entry.1)
                }
                _ => {
                    let next = fresh.len() as u32;
                    Outside::Fresh(*fresh.entry(*o).or_insert(next))
                }
            };
            *out.entry(from).or_default() |= *m != 0;
        }
        out
    }

    fn export_entry(&self, entry: &(usize, String), allow_deref: bool) -> bool {
        allow_deref || !segments(&entry.1).contains(&"*") || self.out.kills.contains_key(entry)
    }

    fn path_type<'b>(&self, root: &'b Type, path: &str) -> &'b Type
    where
        'a: 'b,
    {
        let mut ty = root;
        for part in segments(path) {
            ty = match ty {
                Type::Struct(name) if part.starts_with('.') => self
                    .cx
                    .table
                    .struct_decl(&self.crate_name, name)
                    .and_then(|s| s.fields.iter().find(|(field, _)| field == &part[1..]))
                    .map(|(_, ty)| ty),
                Type::Enum(name) if part.starts_with('?') => self
                    .cx
                    .table
                    .enum_decl(&self.crate_name, name)
                    .and_then(|e| e.variants.iter().find(|v| v.name == part[1..]))
                    .and_then(|v| v.payload.as_ref()),
                Type::Array(elem, _) | Type::NamedArray(elem, _) | Type::Slice(elem)
                    if part.starts_with('[') =>
                {
                    Some(elem.as_ref())
                }
                _ => None,
            }
            .unwrap_or(ty);
        }
        ty
    }

    fn contains_slice_opt(&self, ty: Option<&Type>) -> bool {
        ty.is_some_and(|t| self.contains_slice(t))
    }

    fn path_trackable(&self, ty: &Type, path: &str) -> bool {
        let resolved = Some(self.path_type(ty, path));
        holds_pointer(resolved)
            && !self.drop_releases(resolved)
            && !self.contains_slice_opt(resolved)
    }

    fn pointer_fields(
        &self,
        ty: &Type,
        path: String,
        visiting: &mut BTreeSet<String>,
        fields: &mut Vec<String>,
    ) {
        if !holds_pointer(Some(ty)) {
            return;
        }
        let name = match ty {
            Type::Struct(name) | Type::Enum(name) => {
                if !visiting.insert(name.clone()) {
                    return;
                }
                Some(name)
            }
            _ => None,
        };
        match ty {
            Type::Struct(n) => {
                if let Some(decl) = self.cx.table.struct_decl(&self.crate_name, n) {
                    for (field, ty) in &decl.fields {
                        self.pointer_fields(ty, format!("{path}.{field}"), visiting, fields);
                    }
                }
            }
            Type::Enum(n) => {
                if let Some(decl) = self.cx.table.enum_decl(&self.crate_name, n) {
                    for variant in &decl.variants {
                        if let Some(ty) = &variant.payload {
                            self.pointer_fields(
                                ty,
                                format!("{path}?{}", variant.name),
                                visiting,
                                fields,
                            );
                        }
                    }
                }
            }
            Type::Array(elem, _) | Type::NamedArray(elem, _) => {
                self.pointer_fields(elem, format!("{path}{ANY_INDEX}"), visiting, fields);
            }
            _ => {}
        }
        if let Some(name) = name {
            visiting.remove(name);
        }
        if !path.is_empty() && !self.drop_releases(Some(ty)) {
            fields.push(path);
        }
    }

    fn export_output(&mut self, param: Option<usize>, path: &str, out: OutSlot) {
        let path = portable(path);
        let into = match param {
            Some(i) => {
                if out == OutSlot::from([(Outside::Entry(i, path.clone()), false)]) {
                    return;
                }
                self.out.exits.entry((i, path)).or_default()
            }
            None if out.is_empty() => return,
            None => self.out.rets.entry(path).or_default(),
        };
        for (origin, dead) in out {
            *into.entry(origin).or_default() |= dead;
        }
    }

    fn export_outputs(
        &mut self,
        f: &FnDecl,
        param: Option<usize>,
        paths: &Paths,
        fresh: &mut BTreeMap<Origin, u32>,
    ) {
        let root = param.map_or(&f.ret_ty, |i| &f.params[i].ty);
        for (k, slot) in paths {
            let allow_deref = if param.is_some() {
                true
            } else if self.cx.track_fresh_cells {
                f.ret_ownership != Ownership::Inout
            } else {
                k.is_empty() && root.is_numeric()
            };
            let ty = self.path_type(root, k);
            let releases = allow_deref && self.drop_releases(Some(ty));
            let out = self.outside(slot, fresh, allow_deref && !releases);
            self.export_output(param, k, out);
            if !releases
                || !slot.keys().any(|&o| {
                    self.ids
                        .entry(o)
                        .is_some_and(|(_, path)| split_deref(path).is_some())
                })
            {
                continue;
            }
            let mut fields = Vec::new();
            self.pointer_fields(ty, String::new(), &mut BTreeSet::new(), &mut fields);
            for sub in fields {
                let path = format!("{k}{sub}");
                if paths.contains_key(&path) {
                    continue;
                }
                let mut derived = Slot::new();
                for (&o, &mask) in slot {
                    let id = self.ids.field(o, &sub);
                    *derived.entry(id).or_default() |= mask;
                }
                if !derived.is_empty() {
                    let out = self.outside(&derived, fresh, true);
                    self.export_output(param, &path, out);
                }
            }
        }
    }

    fn cell_outputs(
        &self,
        params: &[Param],
        cells: &super::Cells,
        held: &Paths,
        fresh: &mut BTreeMap<Origin, u32>,
        holder: Option<Origin>,
        allow_deref: bool,
    ) -> BTreeMap<String, OutSlot> {
        let mut outputs = BTreeMap::<String, OutSlot>::new();
        let fresh_holder = holder.is_some();
        for (k, slot) in held {
            let key = if k.is_empty() {
                if !fresh_holder {
                    continue;
                }
                ANY_INDEX.to_string()
            } else {
                portable(k)
            };
            let slot = slot
                .iter()
                .filter_map(|(&o, &mask)| {
                    let (root, path) = self.ids.split(o);
                    let default = path.strip_prefix('*') == Some(k.as_str());
                    let implicit = holder == Some(root) && default;
                    (o == ZERO
                        || self.ids.entry(o).is_some()
                        || (self.cx.track_fresh_cells
                            && ((!implicit && self.ids.is_site(o)) || cells.contains_key(&o))))
                    .then_some((o, mask))
                })
                .collect();
            let mut out = self.outside(&slot, fresh, allow_deref);
            out.retain(|origin, dead| {
                let (idx, path) = match origin {
                    Outside::Fresh(_) => return allow_deref,
                    Outside::Zero => return !fresh_holder,
                    Outside::Entry(idx, path) => (*idx, path),
                };
                if split_deref(path).is_some() {
                    return true;
                }
                let ty = self.path_type(&params[idx].ty, path);
                if !self.drop_releases(Some(ty)) || self.contains_slice(ty) {
                    return !fresh_holder || (holds_pointer(Some(ty)) && !self.contains_slice(ty));
                }
                let mut fields = Vec::new();
                self.pointer_fields(ty, String::new(), &mut BTreeSet::new(), &mut fields);
                for sub in fields {
                    if held.contains_key(&format!("{k}{sub}")) {
                        continue;
                    }
                    let field = Outside::Entry(idx, format!("{path}{sub}"));
                    *outputs
                        .entry(format!("{key}{sub}"))
                        .or_default()
                        .entry(field)
                        .or_default() |= *dead;
                }
                false
            });
            if !out.is_empty() || (!fresh_holder && is_exact(&key)) {
                let into = outputs.entry(key).or_default();
                for (o, dead) in out {
                    *into.entry(o).or_default() |= dead;
                }
            }
        }
        outputs
    }

    fn export_cells(
        &mut self,
        params: &[Param],
        cells: &super::Cells,
        fresh: &mut BTreeMap<Origin, u32>,
    ) {
        for (&o, held) in cells {
            let Some((i, path)) = self.ids.entry(o) else {
                continue;
            };
            let deref = split_deref(path);
            let trackable =
                self.path_trackable(&params[i].ty, deref.map_or(path, |(base, _)| base));
            if deref.is_some() && !trackable {
                continue;
            }
            let path = portable(path);
            for (key, out) in self.cell_outputs(params, cells, held, fresh, None, trackable) {
                let key = if self.out.cells.len() < CELL_LIMIT {
                    key
                } else {
                    ANY_INDEX.to_string()
                };
                let into = self.out.cells.entry((i, path.clone(), key)).or_default();
                for (o, dead) in out {
                    *into.entry(o).or_default() |= dead;
                }
            }
        }
        if !self.cx.track_fresh_cells {
            return;
        }
        let mut start = 0;
        for _ in 0..CELL_LIMIT {
            let end = fresh.len() as u32;
            if start == end {
                break;
            }
            for (o, held) in cells {
                let Some(&id) = fresh.get(o).filter(|id| (start..end).contains(*id)) else {
                    continue;
                };
                for (key, out) in self.cell_outputs(params, cells, held, fresh, Some(*o), true) {
                    let key = if self.out.fresh_cells.len() < FRESH_LIMIT {
                        key
                    } else {
                        ANY_INDEX.to_string()
                    };
                    let into = self.out.fresh_cells.entry((id, key)).or_default();
                    for (o, dead) in out {
                        *into.entry(o).or_default() |= dead;
                    }
                }
            }
            start = end;
        }
        if start < fresh.len() as u32 {
            let frontier: Vec<_> = fresh
                .iter()
                .filter(|(_, id)| **id >= start)
                .map(|(&o, &id)| (o, id))
                .collect();
            for (holder, id) in frontier {
                let mut queue = VecDeque::from([holder]);
                let mut reachable = Slot::from([(holder, 0)]);
                while let Some(o) = queue.pop_front() {
                    if let Some(held) = cells.get(&o) {
                        for (&next, &mask) in held.values().flatten() {
                            let bits = reachable.entry(next).or_insert_with(|| {
                                queue.push_back(next);
                                0
                            });
                            *bits |= mask;
                        }
                    }
                }
                let out = self.outside(&reachable, fresh, true);
                let into = self
                    .out
                    .fresh_cells
                    .entry((id, ANY_INDEX.into()))
                    .or_default();
                for (o, dead) in out {
                    *into.entry(o).or_default() |= dead;
                }
            }
        }
    }

    fn export_kill_indices(&mut self, f: &FnDecl) {
        if !self
            .out
            .kills
            .keys()
            .any(|(_, path)| path.starts_with("*[*]"))
        {
            return;
        }
        let mut assigned = BTreeSet::new();
        assigned_names(&f.body, &mut assigned);
        let mut indices = BTreeMap::new();
        for &origin in &self.log {
            let Some((i, path)) = self.ids.entry(origin) else {
                continue;
            };
            let key = (i, portable(path));
            if !key.1.starts_with("*[*]") || !self.out.kills.contains_key(&key) {
                continue;
            }
            let arg = path
                .strip_prefix("*[")
                .and_then(|p| p.split_once("|0]"))
                .and_then(|(name, _)| {
                    f.params.iter().position(|p| {
                        p.name == name && p.ty.is_numeric() && !assigned.contains(name)
                    })
                });
            indices
                .entry(key)
                .and_modify(|prev| {
                    if *prev != arg {
                        *prev = None;
                    }
                })
                .or_insert(arg);
        }
        self.out.kill_indices = indices
            .into_iter()
            .filter_map(|(k, arg)| Some((k, arg?)))
            .collect();
    }

    pub(super) fn finish(mut self, f: &FnDecl) -> (BorrowReport, Placement, BTreeSet<String>) {
        let params = &f.params;
        let mut fresh = BTreeMap::new();
        if let Some(exit) = self.exit.take() {
            self.export_counts(&exit.st.credits);
            self.export_outputs(f, None, &exit.ret, &mut fresh);
            for (i, (p, (_, v))) in params.iter().zip(&exit.st.vars).enumerate() {
                let by_value = p.ownership != Ownership::Inout && (p.ty.is_numeric() || v.owns);
                if by_value || p.ownership == Ownership::View {
                    continue;
                }
                self.export_outputs(f, Some(i), &v.prov, &mut fresh);
            }
            self.export_cells(params, &exit.st.cells, &mut fresh);
        }
        self.out.coarsen(fresh.len());
        self.export_kill_indices(f);
        (self.report, self.out, self.asked.into_inner())
    }
}
