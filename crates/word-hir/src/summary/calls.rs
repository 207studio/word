use super::*;

#[derive(Default)]
pub(super) struct Invocation {
    callees: BTreeSet<String>,
    pub(super) effects: BTreeSet<String>,
}

pub(super) struct CallScope<'a> {
    pub(super) proof: bool,
    crate_name: &'a str,
    sigs: &'a Signatures<'a>,
    pub(super) locals: Vec<(&'a str, Invocation)>,
}

impl<'a> CallScope<'a> {
    pub(super) fn new(crate_name: &'a str, sigs: &'a Signatures<'a>) -> Self {
        Self {
            proof: false,
            crate_name,
            sigs,
            locals: Vec::new(),
        }
    }

    fn local(&self, name: &str) -> Option<&Invocation> {
        self.locals
            .iter()
            .rev()
            .find(|(n, _)| *n == name)
            .map(|(_, invocation)| invocation)
    }

    fn closure(
        &mut self,
        c: &'a word_ast::ClosureExpr,
        callees: &mut BTreeSet<String>,
        effects: &mut BTreeSet<String>,
    ) {
        let mark = self.locals.len();
        for p in &c.params {
            self.locals.push((&p.name, Invocation::default()));
        }
        match &c.body {
            word_ast::ClosureBody::Expr(e) => self.expr(e, callees, effects),
            word_ast::ClosureBody::Block(body) => self.block(body, callees, effects),
        }
        self.locals.truncate(mark);
    }

    fn arm(
        &mut self,
        arm: &'a word_ast::MatchArm,
        callees: &mut BTreeSet<String>,
        effects: &mut BTreeSet<String>,
    ) {
        let mark = self.locals.len();
        if let Some(binding) = &arm.binding {
            self.locals.push((binding, Invocation::default()));
        }
        self.block(&arm.body, callees, effects);
        self.locals.truncate(mark);
    }

    pub(super) fn block(
        &mut self,
        stmts: &'a [Stmt],
        callees: &mut BTreeSet<String>,
        effects: &mut BTreeSet<String>,
    ) {
        let mark = self.locals.len();
        for s in stmts {
            match &s.kind {
                StmtKind::GhostLet { .. } => {}
                StmtKind::Let { name, value, .. } if matches!(value.kind, ExprKind::Closure(_)) => {
                    let mut invocation = Invocation::default();
                    self.expr(value, &mut invocation.callees, &mut invocation.effects);
                    self.locals.push((name, invocation));
                    continue;
                }
                StmtKind::Let { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::FieldAssign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => {
                    self.expr(value, callees, effects);
                }
                StmtKind::PlaceAssign {
                    target: index,
                    value,
                }
                | StmtKind::IndexAssign { index, value, .. } => {
                    self.expr(index, callees, effects);
                    self.expr(value, callees, effects);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.expr(cond, callees, effects);
                    self.block(then_body, callees, effects);
                    self.block(else_body, callees, effects);
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    ..
                } => {
                    self.block(test_prefix, callees, effects);
                    self.expr(cond, callees, effects);
                    self.block(body, callees, effects);
                }
                StmtKind::Match { scrutinee, arms }
                | StmtKind::LetMatch {
                    scrutinee, arms, ..
                } => {
                    self.expr(scrutinee, callees, effects);
                    for a in arms {
                        self.arm(a, callees, effects);
                    }
                }
                StmtKind::Break
                | StmtKind::Continue
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
            if let StmtKind::Let { name, .. } | StmtKind::LetMatch { name, .. } = &s.kind {
                if self.local(name).is_some() {
                    self.locals.push((name, Invocation::default()));
                }
            }
        }
        self.locals.truncate(mark);
    }

    fn expr(
        &mut self,
        e: &'a Expr,
        callees: &mut BTreeSet<String>,
        effects: &mut BTreeSet<String>,
    ) {
        match &e.kind {
            ExprKind::Closure(c) => self.closure(c, callees, effects),
            ExprKind::Call { callee, args, .. } => {
                if self.proof && matches!(callee.as_str(), "vec_at" | "map_get") {
                    for arg in args {
                        self.expr(arg, callees, effects);
                    }
                    return;
                }
                if let Some(local) = self.local(callee) {
                    callees.extend(local.callees.iter().cloned());
                    effects.extend(local.effects.iter().cloned());
                } else {
                    collect_intrinsic_effects(callee, effects);
                    if callee == "thread.spawn" {
                        if let Some(Expr {
                            kind: ExprKind::Var(target),
                            ..
                        }) = args.first()
                        {
                            if let Some(k) =
                                resolve_callee_key(self.crate_name, target, self.sigs.name_to_key)
                            {
                                callees.insert(k);
                            }
                        }
                    }
                    if let Some(k) =
                        resolve_callee_key(self.crate_name, callee, self.sigs.name_to_key)
                    {
                        callees.insert(k);
                    }
                }
                let proof = self.proof;
                self.proof |= callee == "assert";
                for a in args {
                    if let ExprKind::Var(name) = &a.kind {
                        if let Some(local) = self.local(name) {
                            callees.extend(local.callees.iter().cloned());
                            effects.extend(local.effects.iter().cloned());
                        }
                    }
                    self.expr(a, callees, effects);
                }
                self.proof = proof;
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                callees.extend(
                    self.sigs
                        .method_targets(method, args.len() + 1, None)
                        .cloned(),
                );
                self.expr(receiver, callees, effects);
                for a in args {
                    self.expr(a, callees, effects);
                }
            }
            ExprKind::BinOp(_, _, _) => {
                let mut cur = e;
                let mut rights = Vec::new();
                while let ExprKind::BinOp(_, l, r) = &cur.kind {
                    rights.push(r.as_ref());
                    cur = l;
                }
                self.expr(cur, callees, effects);
                for r in rights.into_iter().rev() {
                    self.expr(r, callees, effects);
                }
            }
            ExprKind::Index(l, r) => {
                self.expr(l, callees, effects);
                self.expr(r, callees, effects);
            }
            ExprKind::UnOp(_, x)
            | ExprKind::Cast(x, _)
            | ExprKind::FieldAccess(x, _)
            | ExprKind::Try(x)
            | ExprKind::ArrayRepeat(x, _)
            | ExprKind::ArrayRepeatConst(x, _) => {
                self.expr(x, callees, effects);
            }
            ExprKind::ArrayLit(xs) => {
                for x in xs {
                    self.expr(x, callees, effects);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, v) in fields {
                    self.expr(v, callees, effects);
                }
            }
            ExprKind::EnumVariant {
                payload: Some(p), ..
            } => {
                self.expr(p, callees, effects);
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.expr(cond, callees, effects);
                self.block(then_body, callees, effects);
                self.block(else_body, callees, effects);
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.expr(scrutinee, callees, effects);
                for a in arms {
                    self.arm(a, callees, effects);
                }
            }
            _ => {}
        }
    }
}

pub(crate) fn collect_intrinsic_effects(callee: &str, effects: &mut BTreeSet<String>) {
    if let Some(required) = word_ast::synchronization_effects(callee) {
        effects.extend(required.iter().map(|e| e.to_string()));
    } else if let Some(effect) = intrinsic_effect(callee) {
        effects.insert(effect.to_owned());
        if matches!(callee, "mem.realloc" | "mem.try_alloc") {
            effects.insert("raw_mem".into());
        }
        if matches!(callee, "fs.read" | "net.recv") {
            effects.insert("mem".into());
        }
    }
}

fn intrinsic_effect(callee: &str) -> Option<&'static str> {
    if callee.starts_with("io.") {
        Some("io")
    } else if matches!(callee, "clock.now_ns" | "time.sleep_ms") {
        Some("clock")
    } else if callee.starts_with("fs.") {
        Some("fs")
    } else if callee.starts_with("net.") {
        Some("net")
    } else if callee.starts_with("os.") {
        Some("os")
    } else if callee.starts_with("hw.") {
        Some("hw")
    } else if matches!(
        callee,
        "mem.alloc" | "mem.try_alloc" | "mem.realloc" | "mem.free" | "slice.store_u8" | "slice.set"
    ) {
        Some("mem")
    } else if matches!(
        callee,
        "mem.put" | "mem.take" | "mem.copy" | "mem.slice" | "mem.place"
    ) {
        Some("raw_mem")
    } else {
        None
    }
}

pub(super) fn compute_sccs(adj: &BTreeMap<String, BTreeSet<String>>) -> Vec<BTreeSet<String>> {
    struct Frame {
        v: String,
        neighbors: Vec<String>,
        pos: usize,
    }
    let mut idx = 0usize;
    let mut indices: HashMap<String, usize> = HashMap::new();
    let mut lowlink: HashMap<String, usize> = HashMap::new();
    let mut on_stack: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<String> = Vec::new();
    let mut out: Vec<BTreeSet<String>> = Vec::new();

    for start in adj.keys() {
        if indices.contains_key(start) {
            continue;
        }
        let mut call_stack: Vec<Frame> = Vec::new();
        let enter = |v: String,
                     adj: &BTreeMap<String, BTreeSet<String>>,
                     idx: &mut usize,
                     indices: &mut HashMap<String, usize>,
                     lowlink: &mut HashMap<String, usize>,
                     on_stack: &mut BTreeSet<String>,
                     stack: &mut Vec<String>,
                     call_stack: &mut Vec<Frame>| {
            let vi = *idx;
            *idx += 1;
            indices.insert(v.clone(), vi);
            lowlink.insert(v.clone(), vi);
            stack.push(v.clone());
            on_stack.insert(v.clone());
            let neighbors: Vec<String> = adj
                .get(&v)
                .map(|ws| {
                    ws.iter()
                        .filter(|w| adj.contains_key(*w))
                        .cloned()
                        .collect()
                })
                .unwrap_or_default();
            call_stack.push(Frame {
                v,
                neighbors,
                pos: 0,
            });
        };
        enter(
            start.clone(),
            adj,
            &mut idx,
            &mut indices,
            &mut lowlink,
            &mut on_stack,
            &mut stack,
            &mut call_stack,
        );
        while let Some(frame) = call_stack.last_mut() {
            if frame.pos < frame.neighbors.len() {
                let w = frame.neighbors[frame.pos].clone();
                frame.pos += 1;
                if !indices.contains_key(&w) {
                    enter(
                        w,
                        adj,
                        &mut idx,
                        &mut indices,
                        &mut lowlink,
                        &mut on_stack,
                        &mut stack,
                        &mut call_stack,
                    );
                } else if on_stack.contains(&w) {
                    let iw = indices[&w];
                    let lv = lowlink.get_mut(&frame.v).unwrap();
                    if iw < *lv {
                        *lv = iw;
                    }
                }
            } else {
                let done = call_stack.pop().unwrap();
                let lv = lowlink[&done.v];
                if lv == indices[&done.v] {
                    let mut comp = BTreeSet::new();
                    while let Some(w) = stack.pop() {
                        on_stack.remove(&w);
                        comp.insert(w.clone());
                        if w == done.v {
                            break;
                        }
                    }
                    out.push(comp);
                }
                if let Some(parent) = call_stack.last() {
                    let plv = lowlink.get_mut(&parent.v).unwrap();
                    if lv < *plv {
                        *plv = lv;
                    }
                }
            }
        }
    }
    out
}
