use crate::interval::extract_lin_bounds;
use crate::smt_bridge::Obligation;
use crate::state::{ConstVal, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use word_ast::ast::*;
use word_hir::{HirExpr, LoopVersion, Place, Projection};
use word_smt::{Formula, LinExpr};
use word_verify_logic::affine::Affine;

type Value = Affine<Place>;
pub(crate) const RANKS: usize = 4;
pub(crate) const REMOVALS: usize = 8;
pub(crate) const ATOMS: usize = 32;
pub(crate) const LOOP_QUERIES: usize = 256;
pub(crate) const FUNCTION_QUERIES: usize = 1024;

#[derive(Default)]
pub(crate) struct Discovery {
    used: Rc<Cell<usize>>,
    limit: Option<usize>,
    selected: BTreeMap<word_own::HirPath, Plan>,
}

impl Discovery {
    pub(crate) fn in_trial(&self) -> bool {
        self.limit.is_some()
    }

    pub(crate) fn selected(&self, path: &word_own::HirPath, st: &VerifyState) -> Option<Plan> {
        let mut plan = self.selected.get(path)?.clone();
        for (key, entry) in plan.bindings.values_mut() {
            *entry = st.current_ssa(key);
        }
        Some(plan)
    }

    pub(crate) fn remember(&mut self, path: &word_own::HirPath, plan: &Plan) {
        if self.in_trial() {
            let mut recipe = plan.clone();
            for (_, entry) in recipe.bindings.values_mut() {
                entry.clear();
            }
            self.selected.insert(path.clone(), recipe);
        }
    }

    pub(crate) fn accept_nested(&mut self, trial: Self) {
        self.selected.extend(trial.selected);
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Frame {
    pub(crate) header: crate::shared::Shared<HashMap<String, String>>,
    pub(crate) ranges: Vec<String>,
    pub(crate) measure: Option<(Expr, LinExpr)>,
    pub(crate) guard_checked: bool,
    pub(crate) audit: Rc<Option<crate::loop_replay::Audit>>,
    pub(crate) written: Vec<Expr>,
    pub(crate) roots: HashSet<String>,
    pub(crate) plan: Rc<Plan>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Clause {
    Le(Value),
    Eq(Value),
    WhenZero(Value, Value),
}

#[derive(Default, Debug, Clone)]
pub(crate) struct Plan {
    bindings: BTreeMap<Place, (String, String)>,
    clauses: Vec<Clause>,
    pub(crate) ranks: Vec<Expr>,
}

impl Plan {
    pub(crate) fn has_clauses(&self) -> bool {
        !self.clauses.is_empty()
    }

    pub(crate) fn digest(&self, cx: &UnitCx<'_, '_>, st: &VerifyState) -> String {
        let bindings: BTreeSet<_> = st
            .locals
            .values()
            .chain(cx.facts.params.values())
            .copied()
            .collect();
        let locals: BTreeMap<_, _> = bindings
            .into_iter()
            .enumerate()
            .map(|(i, id)| (id, i as u64))
            .collect();
        let env = cx
            .facts
            .params
            .iter()
            .chain(st.locals.iter())
            .map(|(name, id)| (name.clone(), format!("$l{}", locals[id])))
            .collect();
        let mut h = word_hash::DomainHasher::new("WORD_PLAN_3");
        h.write_u64(self.clauses.len() as u64);
        for clause in &self.clauses {
            let (kind, first, second) = match clause {
                Clause::Le(a) => ("le", a, None),
                Clause::Eq(a) => ("eq", a, None),
                Clause::WhenZero(a, b) => ("zero", a, Some(b)),
            };
            h.write_tag(kind);
            for value in std::iter::once(first).chain(second) {
                h.write_bytes(&value.constant_term().to_le_bytes());
                h.write_u64(value.terms().len() as u64);
                for (place, coefficient) in value.terms() {
                    h.write_bytes(&coefficient.to_le_bytes());
                    h.write_u64(locals[&place.root]);
                    h.write_u64(place.version as u64);
                    h.write_u64(place.projections.len() as u64);
                    for projection in &place.projections {
                        match projection {
                            Projection::Field(name) => {
                                h.write_tag("field");
                                h.write_str(name);
                            }
                            Projection::Length => h.write_tag("length"),
                            Projection::Model(id) => {
                                let def = cx.view.program.defs.get(*id);
                                h.write_tag("model");
                                h.write_str(&def.crate_name);
                                h.write_str(&def.name);
                            }
                        }
                    }
                }
            }
        }
        h.write_u64(self.ranks.len() as u64);
        for rank in &self.ranks {
            h.write_expression(rank, &env);
        }
        h.finish_hex()
    }

    fn encode(&self, value: &Value, st: &VerifyState) -> Option<LinExpr> {
        value.checked_encode(|p| {
            let (key, entry) = self.bindings.get(p)?;
            Some(LinExpr::var(match p.version {
                LoopVersion::Entry => entry.clone(),
                LoopVersion::Head => st.current_ssa(key),
            }))
        })
    }

    fn formula(&self, c: &Clause, st: &VerifyState) -> Option<Formula> {
        let zero = LinExpr::constant(0);
        Some(match c {
            Clause::Le(v) => Formula::Le(self.encode(v, st)?),
            Clause::Eq(v) => Formula::eq(self.encode(v, st)?, zero),
            Clause::WhenZero(test, v) => Formula::Or(vec![
                Formula::ne(self.encode(test, st)?, zero.clone()),
                Formula::eq(self.encode(v, st)?, zero),
            ]),
        })
    }

    fn add(&mut self, c: Clause) {
        if self.clauses.len() < ATOMS && !self.clauses.contains(&c) {
            self.clauses.push(c);
        }
    }

    fn le(&mut self, left: &Value, right: &Value) {
        if let Some(diff) = left.checked_sub(right) {
            self.add(Clause::Le(diff));
        }
    }

    pub(crate) fn assume(&self, st: &mut VerifyState) {
        let mut initial = BTreeMap::<_, Vec<_>>::new();
        for c in &self.clauses {
            if let Clause::WhenZero(delta, change) = c {
                if let Some(value) = self.encode(change, st) {
                    initial
                        .entry(delta)
                        .or_default()
                        .push(Formula::eq(value, LinExpr::constant(0)));
                }
            } else if let Some(form) = self.formula(c, st) {
                st.path_conds.push(form);
            }
        }
        for (delta, facts) in initial {
            if let Some(test) = self.encode(delta, st) {
                st.path_conds.push(Formula::Or(vec![
                    Formula::ne(test, LinExpr::constant(0)),
                    Formula::And(facts),
                ]));
            }
        }
    }

    pub(crate) fn prune(&mut self, failed: &BTreeSet<usize>) {
        let mut index = 0;
        self.clauses.retain(|_| {
            index += 1;
            !failed.contains(&(index - 1))
        });
    }

    pub(crate) fn filter_entry(&mut self, cx: &UnitCx<'_, '_>, st: &VerifyState) {
        let pool = std::mem::take(&mut self.clauses);
        self.clauses = pool
            .into_iter()
            .filter(|c| {
                self.formula(c, st)
                    .is_some_and(|goal| cx.prove(&st.path_conds, &goal).is_ok())
            })
            .collect();
    }
}

impl UnitCx<'_, '_> {
    pub(crate) fn isolated(&self) -> Self {
        Self {
            fresh_queries: self.fresh_queries.clone(),
            used_z3: self.used_z3.clone(),
            facts: self.facts.clone(),
            entry_ssa: self.entry_ssa.clone(),
            lemma: self.lemma,
            theory: self.theory.clone(),
            named_bools: self.named_bools,
            opaque_counter: self.opaque_counter.clone(),
            definitions: self.definitions.clone(),
            unmodeled_assumption: self.unmodeled_assumption,
            instance_drop: self.instance_drop,
            ..Self::new(self.frozen)
        }
    }

    pub(crate) fn discovery_limit(&self) -> usize {
        self.discovery
            .limit
            .unwrap_or(FUNCTION_QUERIES)
            .min(self.discovery.used.get() + LOOP_QUERIES)
    }

    pub(crate) fn discovery_context(&self, limit: usize) -> Self {
        let mut cx = self.isolated();
        cx.discovery = Discovery {
            used: self.discovery.used.clone(),
            limit: Some(limit),
            selected: BTreeMap::new(),
        };
        cx
    }

    pub(crate) fn discovery_query(&self) -> bool {
        let Some(limit) = self.discovery.limit else {
            return true;
        };
        let used = self.discovery.used.get();
        if used >= limit {
            return false;
        }
        self.discovery.used.set(used + 1);
        true
    }

    pub(crate) fn exhausted(&self, limit: usize) -> bool {
        self.discovery.used.get() >= limit
    }

    pub(crate) fn check_candidates(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        plan: &Plan,
        span: &Span,
        code: &'static str,
    ) {
        for (i, c) in plan.clauses.iter().enumerate() {
            let goal = plan
                .formula(c, st)
                .unwrap_or_else(|| Formula::Unknown("unrepresentable loop candidate".into()));
            if !self.check_obligation(
                f,
                st,
                &goal,
                Obligation {
                    code,
                    msg: "inferred loop invariant does not hold",
                    violated: Some(format!("{goal:?}")),
                    span,
                    hint: "supply an explicit loop invariant",
                },
            ) {
                self.rejected.insert(i);
            }
        }
    }
}

struct Generator<'a, 's, 'p> {
    cx: &'a UnitCx<'s, 'p>,
    st: &'a VerifyState,
    writes: &'a BTreeSet<String>,
    span: Span,
    plan: Plan,
}

fn entry(value: &Value) -> Option<Value> {
    value
        .terms()
        .iter()
        .try_fold(Value::constant(value.constant_term()), |sum, (p, &k)| {
            let mut place = p.clone();
            place.version = LoopVersion::Entry;
            sum.checked_add(&Value::var(place).checked_mul(k)?)
        })
}

fn literal(e: &Expr) -> Option<i128> {
    match &e.kind {
        ExprKind::Int(v) => Some(i128::from(*v)),
        ExprKind::UnOp(UnOp::Neg, x) => literal(x)?.checked_neg(),
        _ => None,
    }
}

fn step_term<'a>(name: &str, expr: &'a Expr) -> Option<(&'a Expr, usize, bool)> {
    let ExprKind::BinOp(op, a, b) = &expr.kind else {
        return None;
    };
    if field_path(a).as_deref() == Some(name) {
        match op {
            BinOp::Add => Some((b, 1, false)),
            BinOp::Sub => Some((b, 1, true)),
            _ => None,
        }
    } else if *op == BinOp::Add && field_path(b).as_deref() == Some(name) {
        Some((a, 0, false))
    } else {
        None
    }
}

fn step(name: &str, expr: &Expr, value: impl Fn(&Expr, usize) -> Option<i128>) -> Option<i128> {
    let (term, side, negative) = step_term(name, expr)?;
    let k = value(term, side)?;
    if negative {
        k.checked_neg()
    } else {
        Some(k)
    }
}

type Update<'a> = (String, &'a Expr, Option<&'a HirExpr>);

fn updates<'a>(
    facts: &crate::hir_view::FnFacts<'a>,
    parent: &word_own::HirPath,
    body: &'a [Stmt],
    out: &mut Vec<Update<'a>>,
) {
    for (i, stmt) in body.iter().enumerate() {
        let path = parent.child(i);
        match &stmt.kind {
            StmtKind::Assign { name, value } => {
                out.push((name.clone(), value, facts.root_expr(&path)))
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => out.push((
                format!("{}.{}", target, fields.join(".")),
                value,
                facts.root_expr(&path),
            )),
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                updates(facts, &path.child(0), then_body, out);
                updates(facts, &path.child(1), else_body, out);
            }
            StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                for (j, arm) in arms.iter().enumerate() {
                    updates(facts, &path.child(j), &arm.body, out);
                }
            }
            _ => {}
        }
    }
}

fn binary(op: BinOp, left: &Expr, right: &Expr) -> Expr {
    Expr {
        kind: ExprKind::BinOp(op, Box::new(left.clone()), Box::new(right.clone())),
        span: left.span,
    }
}

impl Generator<'_, '_, '_> {
    fn place(&mut self, path: &str) -> Option<Value> {
        let mut parts = path.split('.');
        let root = parts.next()?;
        let id = *self
            .st
            .locals
            .get(root)
            .or_else(|| self.cx.facts.params.get(root))?;
        let mut p = Place::head(id);
        let mut ty = self.st.var_types.get(root)?.clone();
        let mut key = root.to_string();
        for field in parts {
            let mut projection = Projection::Field(field.into());
            let prefix = format!("{key}.{field}");
            match &ty {
                Type::Slice(_) if field == "len" => projection = Projection::Length,
                Type::Struct(name) | Type::Generic { name, .. } => {
                    let def = self
                        .cx
                        .view
                        .program
                        .defs
                        .lookup_type(&self.st.crate_name, name)?;
                    let decl = self.cx.types.struct_decl(&self.st.crate_name, name)?;
                    if decl.models.iter().any(|m| m.name == field) {
                        let (model_ty, expanded) = self
                            .cx
                            .resolve_model_path(self.st, None, &prefix, self.span)?;
                        ty = model_ty;
                        key = field_path(&expanded)?;
                        p = p.project(Projection::Model(def)).project(projection);
                        continue;
                    }
                    if decl.crate_name != self.st.crate_name && decl.is_opaque {
                        return None;
                    }
                }
                _ => return None,
            }
            ty = self
                .cx
                .resolve_field_chain_type(&ty, &[field.to_string()])?;
            key = prefix;
            p = p.project(projection);
        }
        if !ty.is_integer() {
            return None;
        }
        for _ in 0..8 {
            let Some((_, e)) = self.cx.resolve_model_path(self.st, None, &key, self.span) else {
                break;
            };
            key = field_path(&e)?;
        }
        if !self.cx.resolve_ssa_key_type(self.st, &key)?.is_integer() {
            return None;
        }
        let binding = (key.clone(), self.st.current_ssa(&key));
        self.plan.bindings.insert(p.clone(), binding.clone());
        let mut pre = p.clone();
        pre.version = LoopVersion::Entry;
        self.plan.bindings.insert(pre, binding);
        Some(Value::var(p))
    }

    fn value(&mut self, e: &Expr) -> Option<Value> {
        self.value_at(0, e)
    }

    fn value_at(&mut self, depth: usize, e: &Expr) -> Option<Value> {
        if depth > 32 {
            return None;
        }
        match &e.kind {
            ExprKind::Int(n) => Some(Value::constant(i128::from(*n))),
            ExprKind::Var(name) if !self.st.var_types.contains_key(name) => {
                let ConstVal::Int(n) = self.cx.const_value(&self.st.crate_name, name)? else {
                    return None;
                };
                Some(Value::constant(n))
            }
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => self.place(&field_path(e)?),
            ExprKind::UnOp(UnOp::Neg, x) => self.value_at(depth + 1, x)?.checked_neg(),
            ExprKind::BinOp(BinOp::Add, a, b) => self
                .value_at(depth + 1, a)?
                .checked_add(&self.value_at(depth + 1, b)?),
            ExprKind::BinOp(BinOp::Sub, a, b) => self
                .value_at(depth + 1, a)?
                .checked_sub(&self.value_at(depth + 1, b)?),
            ExprKind::BinOp(BinOp::Mul, a, b) => {
                if let Some(k) = literal(a) {
                    self.value_at(depth + 1, b)?.checked_mul(k)
                } else {
                    self.value_at(depth + 1, a)?.checked_mul(literal(b)?)
                }
            }
            ExprKind::Call { callee, args, .. } if callee == "slice.len" => {
                self.place(&format!("{}.len", field_path(args.first()?)?))
            }
            ExprKind::Call { callee, args, .. } => self.value_at(
                depth + 1,
                &self
                    .cx
                    .definition_of(&self.st.crate_name, callee, args, depth)?,
            ),
            _ => None,
        }
    }

    fn is_written(&self, key: &str) -> bool {
        self.writes.contains(key)
            || key
                .match_indices('.')
                .any(|(i, _)| self.writes.contains(&key[..i]))
    }

    fn bounds(&self, e: &Expr, node: Option<&HirExpr>) -> Option<(i128, i128)> {
        if let Some(key) = field_path(e) {
            if !self.is_written(&key) && self.st.var_types.contains_key(key.split('.').next()?) {
                if let Some(range) = extract_lin_bounds(
                    &self.st.path_conds,
                    &LinExpr::var(self.st.current_ssa(&key)),
                ) {
                    return Some(range);
                }
            }
        }
        let ty = self
            .cx
            .backend_type(&self.st.crate_name, None, node.map(|n| &n.ty))?;
        ty.int_bounds()
    }

    fn constant(&self, e: &Expr, node: Option<&HirExpr>) -> Option<i128> {
        literal(e).or_else(|| {
            let (low, high) = self.bounds(e, node)?;
            (low == high).then_some(low)
        })
    }

    fn accumulator(
        &mut self,
        name: &str,
        x: &Expr,
        node: Option<&HirExpr>,
        delta: &Value,
        counter: &Value,
        upper: &Value,
    ) -> Option<()> {
        let v = self.place(name)?;
        let change = v.checked_sub(&entry(&v)?)?;
        let ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub), a, b) = &x.kind else {
            return None;
        };
        let (term, side) = if field_path(a).as_deref() == Some(name) {
            (b, 1)
        } else if *op == BinOp::Add && field_path(b).as_deref() == Some(name) {
            (a, 0)
        } else {
            return None;
        };
        let (mut lo, mut hi) = if let Some(k) = literal(term) {
            (k, k)
        } else if self.value(term).as_ref() == Some(counter) {
            let low = self.plan.encode(counter, self.st)?;
            let high = self.plan.encode(upper, self.st)?;
            (
                extract_lin_bounds(&self.st.path_conds, &low)?.0,
                extract_lin_bounds(&self.st.path_conds, &high)?.1,
            )
        } else {
            self.bounds(term, crate::hir_view::child(node, side))?
        };
        if lo != hi {
            let (min, max) = self.cx.resolve_ssa_key_type(self.st, name)?.int_bounds()?;
            if lo <= min && hi >= max {
                return None;
            }
        }
        if *op == BinOp::Sub {
            (lo, hi) = (hi.checked_neg()?, lo.checked_neg()?);
        }
        self.plan.le(&delta.checked_mul(lo.min(0))?, &change);
        self.plan.le(&change, &delta.checked_mul(hi.max(0))?);
        if lo == hi {
            self.plan
                .add(Clause::Eq(change.checked_sub(&delta.checked_mul(lo)?)?));
        }
        Some(())
    }

    fn lift_relation(&mut self, fact: &Formula, names: &BTreeMap<String, Place>) {
        if self.plan.clauses.len() >= ATOMS {
            return;
        }
        match fact {
            Formula::And(xs) => {
                for x in xs {
                    self.lift_relation(x, names);
                }
            }
            Formula::Le(lin) if (2..=4).contains(&lin.coeffs.len()) => {
                let mut relation = Value::constant(lin.constant);
                let mut projected = false;
                for (ssa, &k) in &lin.coeffs {
                    let Some(p) = names.get(ssa.as_str()) else {
                        return;
                    };
                    projected |= !p.projections.is_empty();
                    let Some(next) = Value::var(p.clone())
                        .checked_mul(k)
                        .and_then(|x| relation.checked_add(&x))
                    else {
                        return;
                    };
                    relation = next;
                }
                if projected {
                    self.plan.add(Clause::Le(relation));
                }
            }
            _ => {}
        }
    }

    fn fields(&mut self, delta: &Value) {
        let mut fields = BTreeSet::new();
        for key in self.writes {
            let mut path = key.as_str();
            loop {
                if let Some(ty) = self.cx.resolve_ssa_key_type(self.st, path) {
                    if ty.is_integer() && path.contains('.') {
                        fields.insert(path.to_string());
                    }
                    if let Type::Generic { name, .. } | Type::Struct(name) = ty {
                        if let Some(decl) = self.cx.types.struct_decl(&self.st.crate_name, &name) {
                            fields.extend(decl.models.iter().map(|m| format!("{path}.{}", m.name)));
                        }
                    }
                }
                let Some((parent, _)) = path.rsplit_once('.') else {
                    break;
                };
                path = parent;
            }
        }
        for field in fields {
            if self.plan.clauses.len() >= ATOMS {
                break;
            }
            let Some(value) = self.place(&field) else {
                continue;
            };
            let Some(diff) = entry(&value).and_then(|initial| value.checked_sub(&initial)) else {
                continue;
            };
            self.plan.add(Clause::Eq(diff.clone()));
            if let Some(growth) = diff.checked_sub(delta) {
                self.plan.add(Clause::Eq(growth));
            }
        }
    }

    fn relations(&mut self) {
        let current: BTreeMap<String, Place> = self
            .plan
            .bindings
            .iter()
            .filter(|(p, _)| p.version == LoopVersion::Head)
            .map(|(p, (_, ssa))| (ssa.clone(), p.clone()))
            .collect();
        if current.values().any(|p| !p.projections.is_empty()) {
            for fact in self.st.path_conds.iter() {
                self.lift_relation(fact, &current);
            }
        }
    }

    fn public_model(&self, e: &Expr) -> Option<Expr> {
        let key = field_path(e)?;
        let mut prefix = e;
        while let ExprKind::FieldAccess(base, _) = &prefix.kind {
            prefix = base;
            let path = field_path(prefix)?;
            let ty = self.cx.resolve_ssa_key_type(self.st, &path)?;
            let (Type::Struct(name) | Type::Generic { name, .. }) = ty else {
                continue;
            };
            let decl = self.cx.types.struct_decl(&self.st.crate_name, &name)?;
            for m in &decl.models {
                let projected = format!("{path}.{}", m.name);
                let Some((_, expanded)) = self
                    .cx
                    .resolve_model_path(self.st, None, &projected, e.span)
                else {
                    continue;
                };
                if field_path(&expanded).as_ref() == Some(&key) {
                    return Some(Expr {
                        kind: ExprKind::FieldAccess(Box::new(prefix.clone()), m.name.clone()),
                        span: e.span,
                    });
                }
            }
        }
        None
    }

    fn comparison(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        assignments: &[Update<'_>],
    ) -> Option<()> {
        let (lo, hi) = match op {
            BinOp::Lt | BinOp::Le => (left, right),
            BinOp::Gt | BinOp::Ge => (right, left),
            _ => return None,
        };
        let low_model = self.public_model(lo);
        let high_model = self.public_model(hi);
        let lo = low_model.as_ref().unwrap_or(lo);
        let hi = high_model.as_ref().unwrap_or(hi);
        let lower = self.value(lo)?;
        let Some(upper) = self.value(hi) else {
            if let ExprKind::Call { callee, args, .. } = &hi.kind {
                if op == BinOp::Lt
                    && self.plan.ranks.len() < RANKS
                    && self
                        .cx
                        .definition_of(&self.st.crate_name, callee, args, 0)
                        .is_some()
                {
                    self.plan.le(&Value::constant(0), &lower);
                    self.plan.le(&entry(&lower)?, &lower);
                    self.plan.ranks.push(binary(BinOp::Sub, hi, lo));
                }
            }
            return None;
        };
        let zero = Value::constant(0);
        let mut stride = 1;
        for (key, x, node) in assignments {
            if let Some(k) = step(key, x, |term, side| {
                self.constant(term, crate::hir_view::child(*node, side))
            }) {
                if field_path(lo).as_ref() == Some(key) {
                    stride = stride.max(k);
                }
                if field_path(hi).as_ref() == Some(key) {
                    stride = stride.max(k.checked_neg()?);
                }
            }
        }
        let inclusive = matches!(op, BinOp::Le | BinOp::Ge);
        let pad = stride.checked_sub(i128::from(!inclusive))?;
        let limit = upper.checked_add(&Value::constant(pad))?;
        let lo0 = entry(&lower)?;
        let hi0 = entry(&upper)?;
        let distance = binary(BinOp::Sub, hi, lo);
        for (key, update, _) in assignments {
            let Some((term, _, negative)) = step_term(key, update) else {
                continue;
            };
            if field_path(if negative { hi } else { lo }).as_ref() != Some(key)
                || self.plan.ranks.len() >= RANKS - 2
                || literal(term).is_some()
            {
                continue;
            }
            let Some(stride) = self.value(term) else {
                continue;
            };
            let Some(bound) = upper
                .checked_add(&stride)
                .and_then(|v| v.checked_sub(&Value::constant(i128::from(!inclusive))))
            else {
                continue;
            };
            self.plan.le(&lower, &bound);
            self.plan.ranks.push(binary(BinOp::Add, &distance, term));
        }
        self.plan.le(&zero, &lower);
        self.plan.le(&lower, &limit);
        self.plan.le(&lo0, &lower);
        self.plan.le(&upper, &hi0);
        self.plan.le(&zero, &upper);
        for offset in [pad, 0] {
            if self.plan.ranks.len() == RANKS {
                break;
            }
            if offset == 0 {
                self.plan.ranks.push(distance.clone());
                break;
            }
            let constant = Expr {
                kind: ExprKind::Int(i64::try_from(offset).ok()?),
                span: self.span,
            };
            self.plan
                .ranks
                .push(binary(BinOp::Add, &distance, &constant));
        }
        let down = field_path(hi).is_some_and(|key| self.is_written(&key))
            && !field_path(lo).is_some_and(|key| self.is_written(&key));
        let delta = if down {
            hi0.checked_sub(&upper)?
        } else {
            lower.checked_sub(&lo0)?
        };
        for (name, x, node) in assignments {
            if field_path(lo).as_ref() == Some(name) || field_path(hi).as_ref() == Some(name) {
                continue;
            }
            let Some(v) = self.place(name) else { continue };
            let init = entry(&v)?;
            self.accumulator(name, x, *node, &delta, &lower, &limit);
            if let ExprKind::BinOp(BinOp::BitAnd, left, right) = &x.kind {
                for operand in [right, left] {
                    if let Some(mask) = self.value(operand) {
                        self.plan.le(&v, &mask);
                    }
                }
            }
            self.plan.le(&zero, &v);
            self.plan.le(&v, &zero);
            self.plan.le(&init, &v);
            if inclusive {
                self.plan.le(&v, &upper);
            }
            self.plan.le(&v, &upper.checked_sub(&Value::constant(1))?);
            self.plan
                .add(Clause::WhenZero(delta.clone(), v.checked_sub(&init)?));
        }
        self.fields(&delta);
        Some(())
    }

    fn guard(&mut self, e: &Expr, assignments: &[Update<'_>]) {
        if let ExprKind::BinOp(op, l, r) = &e.kind {
            if *op == BinOp::And {
                self.guard(l, assignments);
                self.guard(r, assignments);
            } else if *op == BinOp::Ne {
                for (counter, bound) in [(l, r), (r, l)] {
                    let Some(path) = field_path(counter) else {
                        continue;
                    };
                    if let Some(stride) = assignments.iter().find_map(|(key, value, node)| {
                        (key == &path)
                            .then(|| {
                                step(key, value, |term, side| {
                                    self.constant(term, crate::hir_view::child(*node, side))
                                })
                            })
                            .flatten()
                    }) {
                        let direction = if stride > 0 { BinOp::Lt } else { BinOp::Gt };
                        self.comparison(direction, counter, bound, assignments);
                    }
                }
            } else {
                self.comparison(*op, l, r, assignments);
            }
        }
    }
}

pub(crate) fn counting_baseline(
    cx: &UnitCx<'_, '_>,
    st: &VerifyState,
    cond: &Expr,
    writes: &BTreeSet<String>,
) -> Plan {
    let ExprKind::BinOp(BinOp::Lt, left, right) = &cond.kind else {
        return Plan::default();
    };
    if !matches!(left.kind, ExprKind::Var(_)) {
        return Plan::default();
    }
    let mut generator = Generator {
        cx,
        st,
        writes,
        span: cond.span,
        plan: Plan::default(),
    };
    let (Some(i), Some(bound)) = (generator.value(left), generator.value(right)) else {
        return Plan::default();
    };
    generator.plan.le(&Value::constant(0), &i);
    generator.plan.le(&i, &bound);
    generator.plan.ranks.push(binary(BinOp::Sub, right, left));
    generator.plan
}

pub(crate) fn generate(
    cx: &UnitCx<'_, '_>,
    st: &VerifyState,
    cond: &Expr,
    body: &[Stmt],
    writes: &BTreeSet<String>,
) -> Plan {
    let mut generator = Generator {
        cx,
        st,
        writes,
        span: cond.span,
        plan: Plan::default(),
    };
    let mut assignments = Vec::new();
    updates(&cx.facts, &cx.facts.path.child(1), body, &mut assignments);
    generator.guard(cond, &assignments);
    generator.relations();
    generator.plan
}
