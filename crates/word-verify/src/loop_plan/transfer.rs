use super::domain::{Interval, Number, State};
use super::*;

fn arithmetic(op: BinOp, a: Number, b: Number) -> Option<Number> {
    Some(match op {
        BinOp::Add => a.add(&b),
        BinOp::Sub => a.add(&b.scale(-1)),
        BinOp::Mul => match (a.range.exact(), b.range.exact()) {
            (Some(k), _) => b.scale(k),
            (_, Some(k)) => a.scale(k),
            _ => return None,
        },
        BinOp::BitAnd => {
            let mask = [a, b]
                .into_iter()
                .filter(|n| n.range.0 >= 0)
                .min_by_key(|n| n.range.1)?;
            let mut value = Number::unknown(Interval(0, mask.range.1));
            value.upper = mask.exact_form();
            value
        }
        _ => return None,
    })
}

pub(super) fn affected(writes: &BTreeSet<String>, key: &str) -> bool {
    writes.contains(key)
        || key
            .match_indices('.')
            .any(|(i, _)| writes.contains(&key[..i]))
}

impl Generator<'_, '_, '_> {
    pub(super) fn key(&self, path: &str) -> String {
        let mut key = path.to_string();
        for _ in 0..8 {
            let Some((_, e)) = self.cx.resolve_model_path(self.st, None, &key, self.span) else {
                break;
            };
            let Some(next) = field_path(&e) else { break };
            if next == key {
                break;
            }
            key = next;
        }
        key
    }

    pub(super) fn initial(&self, key: &str) -> Number {
        let ssa = self.st.current_ssa(key);
        let range = extract_lin_bounds(&self.st.path_conds, &LinExpr::var(ssa))
            .or_else(|| self.cx.resolve_ssa_key_type(self.st, key)?.int_bounds())
            .map_or(Interval::TOP, |(lo, hi)| Interval(lo, hi));
        Number::unknown(range)
    }

    fn read(&self, state: &State, key: &str) -> Number {
        if let Some(value) = state.get(key) {
            return value.clone();
        }
        if affected(self.writes, key) {
            return Number::unknown(Interval::TOP);
        }
        if !self.st.var_types.contains_key(key) {
            if let Some(ConstVal::Int(n)) = self.cx.const_value(&self.st.crate_name, key) {
                return Number::constant(n);
            }
        }
        self.initial(key)
    }

    fn eval(&self, state: &State, e: &Expr, node: Option<&HirExpr>) -> Number {
        let child = |arg: &Expr, i| self.eval(state, arg, crate::hir_view::child(node, i));
        let result = match &e.kind {
            ExprKind::Int(n) => Some(Number::constant(i128::from(*n))),
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => {
                field_path(e).map(|k| self.read(state, &self.key(&k)))
            }
            ExprKind::UnOp(UnOp::Neg, x) => Some(child(x, 0).scale(-1)),
            ExprKind::Cast(_, ty)
                if ty.is_integer()
                    && self.cx.backend_type(
                        &self.st.crate_name,
                        None,
                        crate::hir_view::child(node, 0).map(|n| &n.ty),
                    ) == Some(Type::Bool) =>
            {
                Some(Number::unknown(Interval(0, 1)))
            }
            ExprKind::BinOp(op, a, b) => arithmetic(*op, child(a, 0), child(b, 1)),
            ExprKind::Call { callee, args, .. } => self
                .cx
                .definition_of(self.st, &HashMap::new(), callee, args, 0)
                .map(|x| self.eval(state, &x, None))
                .or_else(|| {
                    let lin = self.cx.expr_to_lin(e, self.st, &HashMap::new())?;
                    if let Some(n) = lin.as_const() {
                        return Some(Number::constant(n));
                    }
                    let (key, _) = self
                        .plan
                        .bindings
                        .values()
                        .find(|(_, ssa)| lin == LinExpr::var(ssa))?;
                    Some(self.read(state, key))
                }),
            _ => None,
        };
        result.unwrap_or_else(|| {
            let range = self
                .cx
                .backend_type(&self.st.crate_name, None, node.map(|n| &n.ty))
                .and_then(|ty| ty.int_bounds())
                .map_or(Interval::TOP, |(lo, hi)| Interval(lo, hi));
            Number::unknown(range)
        })
    }

    pub(super) fn refine(&self, state: &mut State, e: &Expr, positive: bool) -> bool {
        match &e.kind {
            ExprKind::Bool(b) => *b == positive,
            ExprKind::UnOp(UnOp::Not, x) => self.refine(state, x, !positive),
            ExprKind::BinOp(op, a, b)
                if (*op == BinOp::And && positive) || (*op == BinOp::Or && !positive) =>
            {
                self.refine(state, a, positive) && self.refine(state, b, positive)
            }
            ExprKind::BinOp(op, a, b) => {
                let (lo, hi, strict) = match (*op, positive) {
                    (BinOp::Lt, true) | (BinOp::Ge, false) => (a, b, true),
                    (BinOp::Le, true) | (BinOp::Gt, false) => (a, b, false),
                    (BinOp::Gt, true) | (BinOp::Le, false) => (b, a, true),
                    (BinOp::Ge, true) | (BinOp::Lt, false) => (b, a, false),
                    _ => return true,
                };
                let left = self.eval(state, lo, None).range;
                let right = self.eval(state, hi, None).range;
                let gap = i128::from(strict);
                if left.0 > right.1 || (strict && left.0 == right.1) {
                    return false;
                }
                self.restrict(state, lo, Interval(i128::MIN, right.1.saturating_sub(gap)));
                self.restrict(state, hi, Interval(left.0.saturating_add(gap), i128::MAX));
                true
            }
            _ => true,
        }
    }

    fn restrict(&self, state: &mut State, e: &Expr, range: Interval) {
        if let Some(key) = field_path(e) {
            if let Some(n) = state.get_mut(&self.key(&key)) {
                n.range = Interval(n.range.0.max(range.0), n.range.1.min(range.1));
            }
        } else if let ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub), l, r) = &e.kind {
            if let Some(k) = self.eval(state, r, None).range.exact() {
                let shift = if *op == BinOp::Sub {
                    Some(k)
                } else {
                    k.checked_neg()
                };
                if let Some(n) = shift {
                    self.restrict(
                        state,
                        l,
                        Interval(range.0.saturating_add(n), range.1.saturating_add(n)),
                    );
                }
            }
        }
    }

    pub(super) fn transfer(&self, state: &mut State, stmt: &Stmt, path: &word_own::HirPath) {
        let node = self.cx.facts.root_expr(path);
        let mut writes = BTreeSet::new();
        self.cx
            .collect_stmt_mutations(self.f, stmt, Some(path), &mut writes);
        let (target, expr) = match &stmt.kind {
            StmtKind::Let { name, value, .. }
            | StmtKind::GhostLet { name, value, .. }
            | StmtKind::Assign { name, value } => (Some(name.clone()), Some(value)),
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => (Some(format!("{target}.{}", fields.join("."))), Some(value)),
            StmtKind::Expr(e) => (None, Some(e)),
            _ => (None, None),
        };
        let mut updates = State::new();
        if let Some(e) = expr {
            if let Some(key) = target {
                updates.insert(key, self.eval(state, e, node));
            }
            if !writes.is_empty() {
                self.postconditions(state, &mut updates, e, node);
            }
        }
        domain::forget(state, &writes);
        state.extend(updates);
    }

    fn postconditions(&self, state: &State, updates: &mut State, e: &Expr, node: Option<&HirExpr>) {
        let ExprKind::Call { args, .. } = &e.kind else {
            return;
        };
        let Some(sig) = self.cx.signature_at(self.f, e, node) else {
            return;
        };
        let actual = |name: &str| {
            let root = name.split('.').next()?;
            let i = sig
                .params
                .iter()
                .position(|p| p.name == root && p.ownership == Ownership::Inout)?;
            Some(self.key(&format!(
                "{}{}",
                field_path(args.get(i)?)?,
                &name[root.len()..]
            )))
        };
        let mut stack: Vec<_> = sig.ensures.iter().collect();
        while let Some(fact) = stack.pop() {
            match &fact.kind {
                ExprKind::BinOp(BinOp::And, a, b) => stack.extend([a.as_ref(), b.as_ref()]),
                ExprKind::BinOp(BinOp::Eq, a, b) => {
                    for (lhs, rhs) in [(a, b), (b, a)] {
                        let Some(key) = field_path(lhs).and_then(|k| actual(&k)) else {
                            continue;
                        };
                        if !state.contains_key(&key) {
                            continue;
                        }
                        let mut paths = Vec::new();
                        let x = crate::old::rewrite_old(rhs, &mut paths);
                        let mut subst = HashMap::new();
                        for path in paths {
                            if let Some(name) = actual(&path) {
                                crate::old::bind_old(&mut subst, &path, self.read(state, &name));
                            }
                        }
                        for (param, arg) in sig.params.iter().zip(args) {
                            if param.ownership == Ownership::Copy && param.ty.is_integer() {
                                subst.insert(param.name.clone(), self.eval(state, arg, None));
                            }
                        }
                        if let Some(value) = post_value(&subst, &x) {
                            updates.insert(key, value);
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

fn post_value(subst: &HashMap<String, Number>, expr: &Expr) -> Option<Number> {
    match &expr.kind {
        ExprKind::Var(name) => subst.get(name).cloned(),
        ExprKind::Int(n) => Some(Number::constant(i128::from(*n))),
        ExprKind::UnOp(UnOp::Neg, x) => Some(post_value(subst, x)?.scale(-1)),
        ExprKind::BinOp(op, a, b) => arithmetic(*op, post_value(subst, a)?, post_value(subst, b)?),
        _ => None,
    }
}
