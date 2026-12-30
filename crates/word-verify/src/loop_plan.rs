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

mod cfg;
mod domain;
mod suffix;
#[cfg(test)]
mod tests;
mod transfer;

use domain::{Interval, State};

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
    probe: Option<suffix::Probe>,
    selected: BTreeMap<word_own::HirPath, Plan>,
}

impl Discovery {
    pub(crate) fn in_trial(&self) -> bool {
        self.limit.is_some()
    }

    pub(crate) fn selected(
        &self,
        cx: &UnitCx<'_, '_>,
        path: &word_own::HirPath,
        st: &VerifyState,
    ) -> Option<Plan> {
        let mut plan = self.selected.get(path)?.clone();
        for (key, entry) in plan.bindings.values_mut() {
            *entry = st.current_ssa(key);
        }
        for (expr, initial) in plan.sequences.values_mut() {
            *initial = cx.sequence_model(expr, st, &HashMap::new())?.1;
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
    pub(crate) entry: crate::shared::Shared<HashMap<String, String>>,
    pub(crate) return_step: Option<(String, i128)>,
    pub(crate) header: crate::shared::Shared<HashMap<String, String>>,
    pub(crate) ranges: Vec<String>,
    pub(crate) measure: Option<(Expr, LinExpr)>,
    pub(crate) guard_checked: bool,
    pub(crate) exact_counter: Option<String>,
    pub(crate) audit: Rc<Option<crate::loop_replay::Audit>>,
    pub(crate) written: Vec<Expr>,
    pub(crate) roots: HashSet<String>,
    pub(crate) plan: Rc<Plan>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Clause {
    Le(Value),
    Eq(Value),
    Head(Value),
    Exit(Value),
    Residue(Place, i128, i128, Option<i128>),
    After(Value, Value),
    WhenZero(Value, Value),
    Stored(Place, Value, String),
    Growth(Place, i128, Value),
    Suffix(Place, i128, Value),
}

#[derive(Default, Debug, Clone)]
pub(crate) struct Plan {
    bindings: BTreeMap<Place, (String, String)>,
    sequences: BTreeMap<Place, (Expr, LinExpr)>,
    strides: BTreeMap<Place, i128>,
    clauses: Vec<Clause>,
    pub(crate) ranks: Vec<Expr>,
}

impl Plan {
    pub(crate) fn discard_clauses(&mut self) {
        self.clauses.clear();
    }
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
            let sequence;
            let (kind, first, second) = match clause {
                Clause::Stored(p, index, field) => {
                    h.write_str(field);
                    sequence = Value::var(p.clone());
                    ("stored", &sequence, Some(index))
                }
                Clause::Growth(p, k, v) | Clause::Suffix(p, k, v) => {
                    h.write_tag("sequence");
                    h.write_bytes(&k.to_le_bytes());
                    sequence = Value::var(p.clone());
                    let kind = if matches!(clause, Clause::Growth(..)) {
                        "growth"
                    } else {
                        "suffix"
                    };
                    (kind, &sequence, Some(v))
                }
                Clause::Residue(p, stride, residue, exit) => {
                    h.write_bytes(&stride.to_le_bytes());
                    h.write_bytes(&residue.to_le_bytes());
                    sequence = Value::var(p.clone());
                    if let Some(point) = exit {
                        h.write_bytes(&point.to_le_bytes());
                        ("residue_or_exit", &sequence, None)
                    } else {
                        ("residue", &sequence, None)
                    }
                }
                Clause::Head(a) => ("head", a, None),
                Clause::Le(a) => ("le", a, None),
                Clause::After(a, b) => ("after", a, Some(b)),
                Clause::Exit(a) => ("exit", a, None),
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

    fn formula(&self, cx: &UnitCx<'_, '_>, c: &Clause, st: &mut VerifyState) -> Option<Formula> {
        let zero = LinExpr::constant(0);
        Some(match c {
            Clause::Stored(p, index, field) => {
                let (key, initial) = self.bindings.get(p)?;
                let at = self.encode(index, st)?;
                Formula::eq(
                    cx.stored_field(st, initial, at.clone(), field),
                    cx.stored_field(st, &st.current_ssa(key), at, field),
                )
            }
            Clause::Growth(p, k, v) | Clause::Suffix(p, k, v) => {
                let (expr, initial) = self.sequences.get(p)?;
                let (array, len) = cx.sequence_model(expr, st, &HashMap::new())?;
                let growth = len.checked_sub(initial)?;
                let value = self.encode(v, st)?;
                if matches!(c, Clause::Growth(..)) {
                    Formula::eq(growth.checked_scale(*k)?, value)
                } else {
                    let distance = LinExpr::constant(*k);
                    let index = len.checked_sub(&distance)?;
                    Formula::Or(vec![
                        Formula::lt(growth, distance),
                        Formula::lt(index.clone(), zero),
                        Formula::eq(cx.select(&array, index), value),
                    ])
                }
            }
            Clause::Residue(p, stride, residue, exit) => {
                let key = &self.bindings.get(p)?.0;
                let ty = cx.resolve_ssa_key_type(st, key)?;
                let value = LinExpr::var(st.current_ssa(key));
                let rem = cx.quotient_value(
                    st,
                    &ty,
                    BinOp::Mod,
                    value.clone(),
                    LinExpr::constant(*stride),
                );
                let eq = Formula::eq(rem.clone(), LinExpr::constant(*residue));
                let congruent = if *residue == 0 || ty.int_bounds()?.0 >= 0 {
                    eq
                } else {
                    Formula::Or(vec![
                        eq,
                        Formula::eq(rem, LinExpr::constant(residue.checked_sub(*stride)?)),
                    ])
                };
                if let Some(point) = exit {
                    Formula::Or(vec![
                        congruent,
                        Formula::eq(value, LinExpr::constant(*point)),
                    ])
                } else {
                    congruent
                }
            }
            Clause::Le(v) | Clause::Head(v) | Clause::Exit(v) => Formula::Le(self.encode(v, st)?),
            Clause::Eq(v) => Formula::eq(self.encode(v, st)?, zero),
            Clause::After(test, v) => Formula::Or(vec![
                Formula::eq(self.encode(test, st)?, zero),
                Formula::Le(self.encode(v, st)?),
            ]),
            Clause::WhenZero(test, v) => Formula::Or(vec![
                Formula::ne(self.encode(test, st)?, zero.clone()),
                Formula::eq(self.encode(v, st)?, zero),
            ]),
        })
    }

    fn add(&mut self, c: Clause) {
        if !matches!(&c, Clause::Le(v) | Clause::Eq(v) if v.terms().is_empty())
            && self.clauses.len() < ATOMS
            && !self.clauses.contains(&c)
        {
            self.clauses.push(c);
        }
    }

    fn le(&mut self, left: &Value, right: &Value) {
        if let Some(diff) = left.checked_sub(right) {
            self.add(Clause::Le(diff));
        }
    }

    pub(crate) fn assume(&self, cx: &UnitCx<'_, '_>, st: &mut VerifyState) {
        let mut initial = BTreeMap::<_, Vec<_>>::new();
        for c in &self.clauses {
            if matches!(c, Clause::Head(_) | Clause::Exit(_)) {
                continue;
            }
            if let Clause::WhenZero(delta, change) = c {
                if let Some(value) = self.encode(change, st) {
                    initial
                        .entry(delta)
                        .or_default()
                        .push(Formula::eq(value, LinExpr::constant(0)));
                }
            } else if let Some(form) = self.formula(cx, c, st) {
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
        let st = &mut st.clone();
        let pool = std::mem::take(&mut self.clauses);
        self.clauses = pool
            .into_iter()
            .filter_map(|c| {
                if let Clause::After(_, bound) = &c {
                    let plain = Clause::Le(bound.clone());
                    if self
                        .formula(cx, &plain, st)
                        .is_some_and(|goal| cx.prove(&st.path_conds, &goal).is_ok())
                    {
                        return Some(plain);
                    }
                }
                (matches!(c, Clause::Exit(_) | Clause::After(..))
                    || self
                        .formula(cx, &c, st)
                        .is_some_and(|goal| cx.prove(&st.path_conds, &goal).is_ok()))
                .then_some(c)
            })
            .collect();
    }
}

impl UnitCx<'_, '_> {
    pub(crate) fn isolated(&self) -> Self {
        Self {
            work: self.work.clone(),
            work_span: self.work_span,
            fresh_queries: self.fresh_queries.clone(),
            used_z3: self.used_z3.clone(),
            facts: self.facts.clone(),
            entry_ssa: self.entry_ssa.clone(),
            lemma: self.lemma,
            theory: self.theory.clone(),
            slice_offsets: self.slice_offsets.clone(),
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
            probe: None,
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
        self.work.exhausted().is_some() || self.discovery.used.get() >= limit
    }

    pub(crate) fn check_candidates(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        plan: &Plan,
        span: &Span,
        code: &'static str,
    ) {
        let breaking = code == "E_LOOP_INV_BREAK";
        let mut premises = Vec::new();
        if code != "E_LOOP_INV_ENTRY" && plan.clauses.iter().any(|c| matches!(c, Clause::Head(_))) {
            if let Some(frame) = st.active_loop_invs.last() {
                let mut header = st.clone();
                header.ssa_map = frame.header.clone();
                for c in &plan.clauses {
                    if let Clause::Head(v) = c {
                        if let Some(bound) = plan.encode(v, &header) {
                            premises.push(Formula::Le(bound));
                        }
                    }
                }
            }
        }
        for (i, c) in plan.clauses.iter().enumerate() {
            if (matches!(c, Clause::Exit(_)) && !breaking)
                || (matches!(c, Clause::Head(_)) && breaking)
            {
                continue;
            }
            let goal = plan
                .formula(self, c, st)
                .unwrap_or_else(|| Formula::Unknown("unrepresentable loop candidate".into()));
            let base = st.path_conds.len();
            st.path_conds.extend(premises.iter().cloned());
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
            st.path_conds.truncate(base);
        }
    }
}

struct Generator<'a, 's, 'p> {
    cx: &'a UnitCx<'s, 'p>,
    st: &'a VerifyState,
    writes: &'a BTreeSet<String>,
    f: &'a FnDecl,
    translations: Vec<BTreeMap<Place, Value>>,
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

fn binary(op: BinOp, left: &Expr, right: &Expr) -> Expr {
    Expr {
        kind: ExprKind::BinOp(op, Box::new(left.clone()), Box::new(right.clone())),
        span: left.span,
    }
}

impl Generator<'_, '_, '_> {
    fn path_expr(&self, path: &str) -> Expr {
        let mut parts = path.split('.');
        let span = self.span;
        let root = Expr {
            kind: ExprKind::Var(parts.next().unwrap().into()),
            span,
        };
        parts.fold(root, |e, field| Expr {
            kind: ExprKind::FieldAccess(Box::new(e), field.into()),
            span,
        })
    }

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
                        p = p.project(Projection::Model(def)).project(projection);
                        if ty.collection_kind() == Some(CollectionKind::Vector) {
                            self.sequence(path, p, &ty);
                            return None;
                        }
                        key = field_path(&expanded)?;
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
            self.sequence(path, p, &ty);
            return None;
        }
        key = self.key(&key);
        if !self
            .cx
            .resolve_ssa_key_type(self.st, &key)
            .or_else(|| {
                self.cx
                    .resolve_model_path(self.st, None, &key, self.span)
                    .map(|(ty, _)| ty)
            })?
            .is_integer()
        {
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
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => self
                .place(&field_path(e)?)
                .or_else(|| self.place(&field_path(&self.public_model(e)?)?)),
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
                    .definition_of(self.st, &HashMap::new(), callee, args, depth)?,
            ),
            _ => None,
        }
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

    fn fields(&mut self) -> Vec<String> {
        let mut fields = self.writes.clone();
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
        fields
            .into_iter()
            .filter(|field| self.place(field).is_some())
            .collect()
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

    fn movement(&self, value: &Value, changes: &BTreeMap<String, Interval>) -> Interval {
        value
            .terms()
            .iter()
            .fold(Interval::point(0), |sum, (p, &k)| {
                let key = &self.plan.bindings[p].0;
                if transfer::affected(self.writes, key) {
                    sum.add(changes.get(key).copied().unwrap_or(Interval::TOP).scale(k))
                } else {
                    sum
                }
            })
    }

    fn guard(
        &mut self,
        expr: &Expr,
        taken: bool,
        branch: bool,
        changes: &BTreeMap<String, Interval>,
    ) {
        let ExprKind::BinOp(op, a, b) = &expr.kind else {
            return;
        };
        let (lo, hi, strict) = match (*op, taken) {
            (BinOp::And, true) | (BinOp::Or, false) => {
                self.guard(a, taken, branch, changes);
                self.guard(b, taken, branch, changes);
                return;
            }
            (BinOp::Lt, true) | (BinOp::Ge, false) => (a, b, true),
            (BinOp::Le, true) | (BinOp::Gt, false) => (a, b, false),
            (BinOp::Gt, true) | (BinOp::Le, false) => (b, a, true),
            (BinOp::Ge, true) | (BinOp::Lt, false) => (b, a, false),
            (BinOp::Ne, true) | (BinOp::Eq, false) => {
                let Some(d) = self.value(a).and_then(|x| x.checked_sub(&self.value(b)?)) else {
                    return;
                };
                if self.movement(&d, changes).1 < 0 {
                    (b, a, true)
                } else {
                    (a, b, true)
                }
            }
            _ => return,
        };
        self.comparison(lo, hi, strict, branch, changes);
    }

    fn comparison(
        &mut self,
        lo: &Expr,
        hi: &Expr,
        strict: bool,
        branch: bool,
        changes: &BTreeMap<String, Interval>,
    ) -> Option<()> {
        let low_model = self.public_model(lo);
        let high_model = self.public_model(hi);
        let lo = low_model.as_ref().unwrap_or(lo);
        let hi = high_model.as_ref().unwrap_or(hi);
        let lower = self.value(lo)?;
        let upper = self.value(hi)?;
        let difference = lower.checked_sub(&upper)?;
        let motion = self.movement(&difference, changes);
        let mut rank = binary(BinOp::Sub, hi, lo);
        let gap = i128::from(strict);
        let pad = if motion.1 > 0 && motion.1 <= i128::from(i64::MAX) {
            motion.1 - gap
        } else {
            0
        };
        if branch && pad > 0 {
            rank = binary(
                BinOp::Add,
                &rank,
                &Expr {
                    kind: ExprKind::Int(i64::try_from(pad).ok()?),
                    span: self.span,
                },
            );
        }
        if self.plan.ranks.len() < RANKS {
            self.plan.ranks.push(rank);
        }
        let initial = entry(&difference)?;
        let delta = difference.checked_sub(&initial)?;
        self.plan.add(Clause::After(
            delta.clone(),
            difference.checked_sub(&Value::constant(pad))?,
        ));
        self.plan.le(&entry(&lower)?, &lower);
        self.plan.le(&upper, &entry(&upper)?);
        self.plan.le(&Value::constant(0), &lower);
        self.plan.le(&Value::constant(0), &upper);
        if branch {
            self.plan.add(Clause::Exit(
                difference
                    .checked_neg()?
                    .checked_add(&Value::constant(1 - gap))?,
            ));
        }
        if motion.exact().is_none() && pad > 0 {
            self.plan
                .add(Clause::After(delta.clone(), difference.clone()));
        }
        let mut overshoot = pad > 0;
        for edge in &self.translations {
            if let Some(step) =
                difference
                    .terms()
                    .iter()
                    .try_fold(Value::constant(-gap), |sum, (p, &k)| {
                        if !transfer::affected(self.writes, &self.plan.bindings[p].0) {
                            return Some(sum);
                        }
                        sum.checked_add(&edge.get(p)?.checked_mul(k)?)
                    })
            {
                if step.terms().is_empty() && step.constant_term() <= pad {
                    continue;
                }
                overshoot = true;
                self.plan
                    .add(Clause::After(delta.clone(), difference.checked_sub(&step)?));
            }
        }
        if !branch && overshoot {
            self.plan.add(Clause::After(
                delta,
                initial.checked_add(&Value::constant(gap))?,
            ));
        }
        Some(())
    }

    fn infer(&mut self, graph: &cfg::Graph<'_>) -> Option<()> {
        graph.bind(self);
        let lengths: BTreeMap<_, _> = self
            .plan
            .bindings
            .iter()
            .filter_map(|(p, (key, _))| {
                if p.version != LoopVersion::Head || !transfer::affected(self.writes, key) {
                    return None;
                }
                let Type::Generic { args, .. } = self.cx.storage_type(self.st, key)? else {
                    return None;
                };
                let [element] = args.as_slice() else {
                    return None;
                };
                self.cx
                    .record_type(element)
                    .then(|| (key.clone(), p.clone()))
            })
            .collect();
        for (key, p) in lengths {
            let now = Value::var(p.clone());
            self.plan.add(Clause::Eq(now.checked_sub(&entry(&now)?)?));
            for (_, index, field) in self.st.observed_fields.iter().filter(|(k, _, _)| *k == key) {
                if let Some(at) = self.place(index).as_ref().and_then(entry) {
                    self.plan.add(Clause::Stored(p.clone(), at, field.clone()));
                }
            }
        }
        let places: BTreeMap<_, _> = self
            .plan
            .bindings
            .iter()
            .filter(|(p, (key, _))| {
                p.version == LoopVersion::Head && transfer::affected(self.writes, key)
            })
            .map(|(p, (key, _))| (key.clone(), Value::var(p.clone())))
            .collect();
        let symbols: BTreeMap<_, _> = self
            .plan
            .bindings
            .iter()
            .filter(|(p, _)| p.version == LoopVersion::Head)
            .map(|(p, (key, _))| (key.clone(), p.clone()))
            .collect();
        let initial: State = symbols
            .keys()
            .map(|key| (key.clone(), self.initial(key)))
            .collect();
        let mut fuel = 32768;
        let flow = graph.solve(self, &initial, &mut fuel)?;
        let changes = flow.changes();
        let lift = |lin: &domain::Form| {
            lin.terms()
                .iter()
                .try_fold(Value::constant(lin.constant_term()), |sum, (axis, &k)| {
                    let domain::Axis::Head(name) = axis else {
                        return None;
                    };
                    sum.checked_add(&Value::var(symbols.get(name)?.clone()).checked_mul(k)?)
                })
        };
        self.translations = flow
            .steps
            .iter()
            .map(|edge| {
                edge.iter()
                    .filter_map(|(key, step)| Some((symbols.get(key)?.clone(), lift(step)?)))
                    .collect()
            })
            .collect();
        if let Some(back) = &flow.back {
            for (key, v) in &places {
                let Some(after) = back.get(key) else { continue };
                if let Some(bound) = after.upper.as_ref().and_then(lift) {
                    self.plan.le(v, &bound);
                }
            }
        }
        for (index, (guard, taken)) in graph.guards().enumerate() {
            self.guard(guard, taken, index != 0, &changes);
        }
        let mut basis = domain::Basis::default();
        let mut translations = Vec::new();
        for (name, v) in &places {
            let diff = v.checked_sub(&entry(v)?)?;
            let exact = changes.get(name).and_then(|d| d.exact());
            let motion = exact.map(domain::Form::constant).or_else(|| {
                flow.back
                    .as_ref()?
                    .get(name)?
                    .exact_form()?
                    .checked_sub(&domain::origin(name))
            });
            if let Some(step) = motion {
                if let Some(eq) = basis.insert(step, diff.clone()) {
                    self.plan.add(Clause::Eq(eq));
                }
            }
            if let Some(k) = exact.filter(|&k| k != 0) {
                translations.push((k, diff));
            }
        }
        if !self.plan.sequences.is_empty() {
            for (key, p) in &symbols {
                if let Some(step) = changes.get(key).and_then(|d| d.exact()) {
                    self.plan.strides.insert(p.clone(), step);
                }
            }
        }
        if let Some((k, anchor)) = translations.iter().min_by_key(|(k, _)| k.unsigned_abs()) {
            let distance = anchor.checked_mul(k.signum())?;
            let stride = k.checked_abs()?;
            for (name, v) in &places {
                let diff = v.checked_sub(&entry(v)?)?;
                if &diff == anchor {
                    continue;
                }
                let delta = changes.get(name).copied().unwrap_or(Interval::TOP);
                if let Some(point) = flow
                    .back
                    .as_ref()
                    .and_then(|s| s.get(name))
                    .and_then(|x| x.range.exact())
                {
                    let offset = v.checked_sub(&Value::constant(point))?;
                    self.plan
                        .add(Clause::After(distance.clone(), offset.checked_neg()?));
                    self.plan.add(Clause::After(distance.clone(), offset));
                }
                if delta.exact().is_none() {
                    let (lo, hi) = self
                        .cx
                        .resolve_ssa_key_type(self.st, name)
                        .and_then(|ty| ty.int_bounds())
                        .unwrap_or((i128::MIN, i128::MAX));
                    let scaled = diff.checked_mul(stride)?;
                    if let Some(bound) = distance.checked_mul(delta.0).filter(|_| delta.0 > lo) {
                        self.plan.le(&bound, &scaled);
                    }
                    if let Some(bound) = distance.checked_mul(delta.1).filter(|_| delta.1 < hi) {
                        self.plan.le(&scaled, &bound);
                    }
                    if delta.0 <= lo || delta.1 >= hi {
                        self.plan.add(Clause::WhenZero(distance.clone(), diff));
                    }
                }
            }
        }
        for (name, v) in places {
            if !changes.contains_key(&name)
                && flow
                    .back
                    .as_ref()
                    .and_then(|s| s.get(&name))
                    .is_some_and(|x| x.range.exact().is_some())
            {
                continue;
            }
            let head = flow.head[&name].range;
            let exit = flow
                .exit
                .as_ref()
                .and_then(|s| s.get(&name))
                .map(|v| v.range);
            let range = exit.map_or(head, |out| head.join(out));
            let bounds = self
                .cx
                .resolve_ssa_key_type(self.st, &name)
                .and_then(|ty| ty.int_bounds())
                .unwrap_or((i128::MIN, i128::MAX));
            if let (Some(step), Some(start)) = (
                changes
                    .get(&name)
                    .and_then(|d| d.exact())
                    .and_then(i128::checked_abs),
                initial[&name].range.exact(),
            ) {
                if step > 1 && step <= bounds.1 {
                    let residue = start.rem_euclid(step);
                    let clause =
                        |point| Clause::Residue(symbols[&name].clone(), step, residue, point);
                    self.plan.add(clause(None));
                    if let Some(point) = exit.and_then(Interval::exact) {
                        if point.rem_euclid(step) != residue {
                            self.plan.add(clause(Some(point)));
                        }
                    }
                }
            }
            if head.0 > range.0 {
                self.plan
                    .add(Clause::Head(Value::constant(head.0).checked_sub(&v)?));
            }
            if head.1 < range.1 {
                self.plan
                    .add(Clause::Head(v.checked_sub(&Value::constant(head.1))?));
            }
            if range.0 > bounds.0 {
                self.plan.le(&Value::constant(range.0), &v);
            }
            if range.1 < bounds.1 {
                self.plan.le(&v, &Value::constant(range.1));
            }
        }
        self.relations();
        Some(())
    }
}

pub(crate) fn generate(
    cx: &UnitCx<'_, '_>,
    f: &FnDecl,
    st: &VerifyState,
    cond: &Expr,
    body: &[Stmt],
    writes: &BTreeSet<String>,
) -> (Plan, Vec<Expr>) {
    let mut g = Generator {
        cx,
        f,
        translations: Vec::new(),
        st,
        writes,
        span: cond.span,
        plan: Plan::default(),
    };
    let graph = cfg::Graph::new(&g, cond, body, &cx.facts.path);
    let fields = g.fields();
    g.infer(&graph);
    let mut candidates = Vec::new();
    if g.plan.ranks.is_empty() && crate::summary::stmts_contain_break(body) {
        candidates.extend(
            fields
                .iter()
                .filter(|field| transfer::affected(writes, &g.key(field)))
                .take(RANKS)
                .map(|field| g.path_expr(field)),
        );
    }
    (g.plan, candidates)
}

impl UnitCx<'_, '_> {
    pub(crate) fn check_exit_candidates(
        &mut self,
        f: &FnDecl,
        plan: &Plan,
        edge: &mut VerifyState,
        joined: &mut VerifyState,
        span: &Span,
    ) {
        for (i, c) in plan.clauses.iter().enumerate() {
            if !matches!(c, Clause::Exit(_)) {
                continue;
            }
            let goal = plan
                .formula(self, c, edge)
                .unwrap_or_else(|| Formula::Unknown("unrepresentable exit".into()));
            if self.check_obligation(
                f,
                edge,
                &goal,
                Obligation {
                    code: "E_LOOP_INV_BREAK",
                    msg: "inferred exit condition does not hold",
                    violated: Some(format!("{goal:?}")),
                    span,
                    hint: "prove the condition on every loop exit",
                },
            ) {
                if let Some(form) = plan.formula(self, c, joined) {
                    joined.path_conds.push(form);
                }
            } else {
                self.rejected.insert(i);
            }
        }
    }
}
