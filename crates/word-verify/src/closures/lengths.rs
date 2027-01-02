use crate::confirm::Model;
use crate::{fn_canonical_key, hir_view::HirView, summary::field_path};
use std::collections::{BTreeMap, BTreeSet};
use word_ast::*;
use word_smt::{Formula, LinExpr};

pub(crate) type Bounds = BTreeMap<String, Facts>;
type Coefficients = BTreeMap<String, i128>;

#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct Facts {
    inequalities: BTreeMap<Coefficients, i128>,
    excluded: BTreeSet<(String, i128)>,
    pub(crate) unreachable: bool,
    update: Option<String>,
}

impl Facts {
    fn add(&mut self, form: Formula) {
        match form {
            Formula::Le(lin) if !lin.coeffs.is_empty() => {
                if lin.constant > 0 && lin.coeffs.len() == 1 {
                    self.excluded
                        .extend(lin.coeffs.keys().map(|name| (name.clone(), 0)));
                }
                self.inequalities
                    .entry(lin.coeffs)
                    .and_modify(|c| *c = (*c).max(lin.constant))
                    .or_insert(lin.constant);
            }
            Formula::And(parts) => {
                for p in parts {
                    self.add(p);
                }
            }
            _ => {}
        }
    }

    fn intersect(&mut self, other: &Self) {
        if other.unreachable {
            return;
        }
        if self.unreachable {
            *self = other.clone();
            return;
        }
        self.inequalities.retain(|terms, constant| {
            if let Some(c) = other.inequalities.get(terms) {
                *constant = (*constant).min(*c);
                true
            } else {
                false
            }
        });
        self.excluded.retain(|pair| other.excluded.contains(pair));
    }

    fn translate(&self, names: &BTreeMap<String, String>, out: &mut Self) {
        out.unreachable |= self.unreachable;
        for (terms, &constant) in &self.inequalities {
            let coeffs = terms
                .iter()
                .map(|(k, v)| Some((names.get(k)?.clone(), *v)))
                .collect::<Option<BTreeMap<_, _>>>();
            if let Some(coeffs) = coeffs {
                out.add(Formula::Le(LinExpr { coeffs, constant }));
            }
        }
        out.excluded.extend(
            self.excluded
                .iter()
                .filter_map(|(n, v)| Some((names.get(n)?.clone(), *v))),
        );
    }

    pub(crate) fn formulas(&self, lookup: impl Fn(&str) -> Option<LinExpr>) -> Vec<Formula> {
        if self.unreachable {
            return vec![Formula::False];
        }
        let mut forms = Vec::new();
        for (terms, &constant) in &self.inequalities {
            let lin = terms
                .iter()
                .try_fold(LinExpr::constant(constant), |sum, (name, k)| {
                    sum.checked_add(&lookup(name)?.checked_scale(*k)?)
                });
            forms.push(lin.map_or(Formula::False, Formula::Le));
        }
        for (name, value) in &self.excluded {
            if *value == 0
                && self
                    .inequalities
                    .iter()
                    .any(|(terms, c)| *c > 0 && terms.len() == 1 && terms.contains_key(name))
            {
                continue;
            }
            forms.push(lookup(name).map_or(Formula::False, |x| {
                Formula::ne(x, LinExpr::constant(*value))
            }));
        }
        forms
    }

    pub(crate) fn hash(&self, h: &mut word_hash::DomainHasher) {
        h.write_tag(if self.unreachable {
            "UnreachableCapture"
        } else {
            "CaptureFacts"
        });
        if let Some(update) = &self.update {
            h.write_tag("CaptureUpdate");
            h.write_str(update);
        }
        h.write_u64(self.inequalities.len() as u64);
        for (terms, c) in &self.inequalities {
            h.write_u64(terms.len() as u64);
            for (name, k) in terms {
                h.write_str(name);
                h.write_bytes(&k.to_le_bytes());
            }
            h.write_bytes(&c.to_le_bytes());
        }
        h.write_u64(self.excluded.len() as u64);
        for (name, value) in &self.excluded {
            h.write_str(name);
            h.write_bytes(&value.to_le_bytes());
        }
    }
}

pub(crate) fn captured(f: &FnDecl, p: &Param) -> bool {
    f.mono_origin.is_some()
        && matches!(p.ty, Type::Slice(_))
        && (is_closure_body_name(&f.name)
            || is_static_instance_name(&f.name)
                && (p.name.starts_with("__env_") || p.name.contains("$slice")))
}

#[derive(Clone)]
struct VectorLength {
    storage: String,
    sequence: String,
}

fn vector_length(types: &word_own::TypeTable, owner: &str, ty: &Type) -> Option<VectorLength> {
    let decl = |owner: &str, ty: &Type| match ty {
        Type::Struct(name) | Type::Generic { name, .. } => types.struct_decl(owner, name),
        _ => None,
    };
    let mut current = decl(owner, ty)?;
    let sequence = current
        .models
        .iter()
        .find(|m| m.ty.collection_kind() == Some(CollectionKind::Vector))?
        .name
        .clone();
    let mut path = String::new();
    for _ in 0..8 {
        if current.collection_kind() != Some(CollectionKind::Vector) {
            return None;
        }
        let len = current
            .models
            .iter()
            .find(|m| m.name == stringify!(len) && !m.is_ghost && m.ty == Type::I64)?;
        let seq = current
            .models
            .iter()
            .find(|m| !m.is_ghost && m.ty.collection_kind() == Some(CollectionKind::Vector))?;
        let length = field_path(&len.expr)?;
        if let Some(extent) = crate::content::trusted_clause(&seq.expr) {
            return (field_path(extent)? == length
                && current
                    .fields
                    .iter()
                    .any(|(k, t)| *k == length && *t == Type::I64))
            .then(|| VectorLength {
                storage: format!("{path}{length}"),
                sequence,
            });
        }
        let prefix = length.strip_suffix(".len")?;
        let sequence = field_path(&seq.expr)?;
        let (base, field) = sequence.split_once('.')?;
        if base != prefix {
            return None;
        }
        let (_, inner) = current.fields.iter().find(|(k, _)| k == prefix)?;
        current = decl(&current.crate_name, inner)?;
        if !current
            .models
            .iter()
            .any(|m| m.name == field && m.ty.collection_kind() == Some(CollectionKind::Vector))
        {
            return None;
        }
        path.push_str(prefix);
        path.push('.');
    }
    None
}

fn capture_key(types: &word_own::TypeTable, f: &FnDecl, p: &Param) -> Option<(String, bool)> {
    if captured(f, p) {
        return Some((format!("{}.len", p.name), true));
    }
    if scalar_capture(f, p) {
        return Some((p.name.clone(), false));
    }
    if f.mono_origin.is_none()
        || p.ownership != Ownership::View
        || !(is_closure_body_name(&f.name) && p.name.starts_with("__capture_")
            || is_static_instance_name(&f.name) && p.name.starts_with("__env_"))
    {
        return None;
    }
    let path = vector_length(types, &f.crate_name, &p.ty)?;
    Some((format!("{}.{}", p.name, path.storage), true))
}

pub(crate) fn scalar_capture(f: &FnDecl, p: &Param) -> bool {
    f.mono_origin.is_some()
        && (p.ty.is_integer() || p.ty == Type::Bool)
        && p.ownership != Ownership::Inout
        && (is_closure_body_name(&f.name) && p.name.starts_with("__capture_")
            || is_static_instance_name(&f.name) && p.name.starts_with("__env_"))
}

fn literal_interval(pred: &Expr) -> Option<(i128, i128)> {
    let range = pred.range_spec()?;
    let lo = range.lower.pattern_integer()?;
    let hi = range
        .upper
        .pattern_integer()?
        .checked_sub(i128::from(!range.upper_closed))?;
    (lo <= hi).then_some((lo, hi))
}

pub(crate) fn free_capture(
    program: &Program,
    f: &FnDecl,
    p: &Param,
    entry: &crate::facts::Facts,
) -> bool {
    let Some(index) = f.params.iter().position(|param| param.name == p.name) else {
        return false;
    };
    let types = word_own::TypeTable::new(program);
    let slot = format!("{}_slot_{index}", f.name);
    let mut free_binding = false;
    let mut pending = vec![(f.name.as_str(), (0..f.params.len()).collect::<Vec<_>>())];
    let mut seen = BTreeSet::new();
    while let Some((target, positions)) = pending.pop() {
        if !seen.insert(target) {
            continue;
        }
        for owner in &program.functions {
            let forwarding = is_static_instance_name(&owner.name);
            if !owner.requires.is_empty()
                || owner
                    .params
                    .iter()
                    .filter_map(|p| p.refinement.as_ref())
                    .any(|pred| literal_interval(pred).is_none())
                || is_closure_body_name(&owner.name)
                || !forwarding && owner.crate_name != f.crate_name
            {
                continue;
            }
            let mut direct = false;
            visit_sites(
                true,
                program,
                &types,
                owner,
                |name, _, state| {
                    if forwarding || name != slot {
                        return;
                    }
                    free_binding |= state.free_input(owner, name, p, entry).is_some()
                        || state
                            .locals
                            .path(name)
                            .and_then(|v| v.as_const())
                            .is_some_and(|value| {
                                crate::interval::extract_lin_bounds(entry, &LinExpr::var(&p.name))
                                    == Some((value, value))
                            });
                },
                |expr, state| {
                    let ExprKind::Call { callee, args, .. } = &expr.kind else {
                        return;
                    };
                    if callee != target || !state.unchanged(callee) {
                        return;
                    }
                    let mut inputs = Vec::with_capacity(positions.len());
                    for (&pos, param) in positions.iter().zip(&f.params) {
                        let Some(ExprKind::Var(name)) = args.get(pos).map(|arg| &arg.kind) else {
                            return;
                        };
                        let Some(i) = state.free_input(owner, name, param, entry) else {
                            return;
                        };
                        if inputs.contains(&i) {
                            return;
                        }
                        inputs.push(i);
                    }
                    if !forwarding {
                        direct = true;
                    } else if owner.params[inputs[index]].name.starts_with("__env_") {
                        pending.push((owner.name.as_str(), inputs));
                    }
                },
            );
            if direct {
                return true;
            }
        }
    }
    free_binding
        && !program.functions.iter().any(|owner| {
            let mut called = false;
            walk_sites(
                program,
                &types,
                owner,
                |_, _, _| {},
                |expr, _| {
                    if matches!(&expr.kind, ExprKind::Call { callee, .. } if callee == &f.name) {
                        called = true;
                    }
                },
            );
            called
        })
}

impl crate::UnitCx<'_, '_> {
    pub(crate) fn vector_capture(&self, f: &FnDecl, name: &str) -> Option<String> {
        let param = f.params.iter().find(|p| p.name == name)?;
        let (key, length) = capture_key(&self.types, f, param)?;
        (length && !captured(f, param)).then_some(key)
    }

    pub(crate) fn reaches_capture(&self, f: &FnDecl, goal: &Formula, model: &Model) -> bool {
        let captures: Model = f
            .params
            .iter()
            .filter_map(|p| {
                let (key, _) = capture_key(&self.types, f, p)?;
                Some((key.clone(), *model.get(&key)?))
            })
            .collect();
        let mut inputs = captures.clone();
        let used = goal.vars();
        for p in &f.params {
            if used.contains(&p.name)
                && !p.name.starts_with("__capture_")
                && (p.ty.is_integer() || p.ty == Type::Bool)
            {
                if let Some(&n) = model.get(&p.name) {
                    inputs.insert(p.name.clone(), n);
                }
            }
        }
        let fails = |part: &Formula| {
            part.vars().iter().all(|v| inputs.contains_key(v)) && part.eval(&inputs) == Some(false)
        };
        if captures.is_empty()
            || !(fails(goal) || matches!(goal, Formula::And(parts) if parts.iter().any(fails)))
        {
            return false;
        }
        let sources = crate::names::capture_names(self.program, &f.crate_name, &f.name);
        let proposal: Model = captures
            .iter()
            .filter_map(|(name, v)| {
                let root = name.split('.').next()?;
                Some((sources.get(root)?.clone(), *v))
            })
            .collect();
        self.program
            .functions
            .iter()
            .filter(|owner| {
                owner.crate_name == f.crate_name
                    && !is_closure_body_name(&owner.name)
                    && !is_static_instance_name(&owner.name)
                    && !owner.is_proof()
            })
            .any(|owner| {
                let mut bounds = crate::facts::Facts::default();
                let entry = entry_snapshot(self.program, owner, Some(&self.types));
                bounds.extend(entry.guards.formulas(|n| Some(LinExpr::var(n))));
                let vectors = &entry.locals.vectors;
                let sizes: &[i128] = if vectors.is_empty() {
                    &[0]
                } else {
                    &[32, 2, 1, 0]
                };
                crate::concrete::inputs(owner, &bounds, &proposal)
                    .into_iter()
                    .any(|mut input| {
                        sizes.iter().any(|&n| {
                            for name in vectors.keys() {
                                input
                                    .insert(name.clone(), proposal.get(name).copied().unwrap_or(n));
                            }
                            self.capture_path(owner, f, &inputs, input.clone(), 0)
                                .is_some()
                        })
                    })
            })
    }

    fn capture_path(
        &self,
        owner: &FnDecl,
        target: &FnDecl,
        captures: &Model,
        mut values: Model,
        depth: usize,
    ) -> Option<()> {
        if depth > 8 {
            return None;
        }
        for p in &owner.params {
            if let Some(path) = vector_length(&self.types, &owner.crate_name, &p.ty) {
                let n = values.remove(&p.name)?;
                values.insert(format!("{}.len", p.name), n);
                values.insert(format!("{}.{}", p.name, path.storage), n);
            } else {
                let v = *values.get(&p.name)?;
                let (lo, hi) = if p.ty == Type::Bool {
                    (0, 1)
                } else {
                    p.ty.int_bounds()?
                };
                if !(lo..=hi).contains(&v) {
                    return None;
                }
                if let Some(pred) = &p.refinement {
                    let (lo, hi) = literal_interval(pred)?;
                    if !(lo..=hi).contains(&v) {
                        return None;
                    }
                }
            }
        }
        for c in &self.program.consts {
            if c.crate_name == owner.crate_name {
                if let Some(n) = c.value.pattern_integer() {
                    values.entry(c.name.clone()).or_insert(n);
                }
            }
        }
        let eval = crate::concrete::eval;
        if !owner
            .requires
            .iter()
            .all(|req| eval(req, &values) == Some(1))
        {
            return None;
        }
        let mut pending: Vec<_> = owner.body.iter().rev().collect();
        for _ in 0..128 {
            let stmt = pending.pop()?;
            let e = match &stmt.kind {
                StmtKind::Let { value, .. }
                | StmtKind::Assign { value, .. }
                | StmtKind::Return(value)
                | StmtKind::Expr(value) => value,
                StmtKind::If { cond, .. } | StmtKind::While { cond, .. } => cond,
                StmtKind::GhostLet { .. } => continue,
                _ => return None,
            };
            if let ExprKind::Call { callee, args, .. } = &e.kind {
                let next = self.view.contracts().function(&owner.crate_name, callee)?;
                if next.params.len() != args.len() {
                    return None;
                }
                if next.name == target.name && next.crate_name == target.crate_name {
                    for (p, arg) in target.params.iter().zip(args) {
                        if p.name.starts_with("__capture_") {
                            let (key, length) = capture_key(&self.types, target, p)?;
                            let value = if length {
                                *values.get(&format!("{}.len", field_path(arg)?))?
                            } else {
                                eval(arg, &values)?
                            };
                            if value != *captures.get(&key)? {
                                return None;
                            }
                        } else if let Some(v) = eval(arg, &values) {
                            if captures.get(&p.name).is_some_and(|actual| *actual != v) {
                                return None;
                            }
                            if let Some(pred) = &p.refinement {
                                let (lo, hi) = literal_interval(pred)?;
                                if !(lo..=hi).contains(&v) {
                                    return None;
                                }
                            }
                        } else if p.refinement.is_some()
                            || p.ownership != Ownership::View
                            || self.projection_kind(owner, arg) != Some(Ownership::View)
                        {
                            return None;
                        }
                    }
                    return Some(());
                }
                if !is_static_instance_name(&next.name) {
                    return None;
                }
                let mut inputs = Model::new();
                for (p, arg) in next.params.iter().zip(args) {
                    let v = if let Some(path) = vector_length(&self.types, &next.crate_name, &p.ty)
                    {
                        *values.get(&format!("{}.{}", field_path(arg)?, path.storage))?
                    } else {
                        eval(arg, &values)?
                    };
                    inputs.insert(p.name.clone(), v);
                }
                return self.capture_path(next, target, captures, inputs, depth + 1);
            }
            match &stmt.kind {
                StmtKind::Let {
                    name,
                    refinement: None,
                    ..
                } => {
                    if values.contains_key(name) {
                        return None;
                    }
                    if let Some(v) = eval(e, &values) {
                        values.insert(name.clone(), v);
                    } else if field_path(e).is_none() {
                        return None;
                    }
                }
                StmtKind::Assign { name, .. } => *values.get_mut(name)? = eval(e, &values)?,
                StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    let branch = if eval(e, &values)? != 0 {
                        then_body
                    } else {
                        else_body
                    };
                    pending.extend(branch.iter().rev());
                }
                StmtKind::While {
                    test_prefix, body, ..
                } if test_prefix.is_empty() => {
                    if eval(e, &values)? != 0 {
                        pending.push(stmt);
                        pending.extend(body.iter().rev());
                    }
                }
                _ => return None,
            }
        }
        None
    }
}

fn literal_length(value: &Expr) -> Option<i128> {
    let n = match &value.kind {
        ExprKind::Str(text) => text.len() as i128,
        ExprKind::Call { callee, args, .. } => {
            let [_, lo, end] = args.as_slice() else {
                return None;
            };
            let end = end.pattern_integer()?;
            match callee.as_str() {
                "slice.from_array" => end,
                "slice.sub" | "slice.subslice" => end.checked_sub(lo.pattern_integer()?)?,
                _ => return None,
            }
        }
        _ => return None,
    };
    (n > 0).then_some(n)
}

fn length_update(sig: &FnDecl, path: &str, before: Option<i128>) -> Option<i128> {
    word_verify_contracts::requirements(&sig.ensures).find_map(|ens| {
        let ExprKind::BinOp(BinOp::Eq, l, r) = &ens.kind else {
            return None;
        };
        if field_path(l)? != path {
            return None;
        }
        let length = if let Some(n) = r.pattern_integer() {
            n
        } else {
            let ExprKind::BinOp(BinOp::Add, old, delta) = &r.kind else {
                return None;
            };
            let ExprKind::Call { callee, args, .. } = &old.kind else {
                return None;
            };
            if callee != "old" || args.len() != 1 || field_path(&args[0])? != path {
                return None;
            }
            before?.checked_add(delta.pattern_integer()?)?
        };
        Some(length)
    })
}

#[derive(Clone, Default)]
struct Locals {
    values: BTreeMap<String, LinExpr>,
    aliases: BTreeSet<String>,
    length_reads: BTreeSet<String>,
    vectors: BTreeMap<String, VectorLength>,
    version: usize,
}

impl Locals {
    fn direct(&self, name: &str) -> bool {
        !self.values.contains_key(name) || self.aliases.contains(name)
    }

    fn path(&self, path: &str) -> Option<LinExpr> {
        if let Some(v) = self.values.get(path) {
            return Some(v.clone());
        }
        if let Some((root, tail)) = path.split_once('.') {
            if let Some(v) = self.values.get(root) {
                let name = crate::state::single_var(v)?;
                return Some(LinExpr::var(format!("{name}.{tail}")));
            }
        }
        Some(LinExpr::var(path))
    }

    fn bind(&mut self, name: &str, rhs: Option<&Expr>) {
        self.aliases.remove(name);
        let value = rhs.and_then(|e| self.value(e, false));
        let length = rhs.and_then(|e| self.value(e, true));
        self.version += 1;
        let symbol = format!("$local{}:{name}", self.version);
        self.values.insert(
            name.to_owned(),
            value.unwrap_or_else(|| LinExpr::var(&symbol)),
        );
        self.values.insert(
            format!("{name}.len"),
            length.unwrap_or_else(|| LinExpr::var(format!("{symbol}.len"))),
        );
    }

    fn value(&self, e: &Expr, length: bool) -> Option<LinExpr> {
        if length {
            if let Some(n) = literal_length(e) {
                return Some(LinExpr::constant(n));
            }
            return self.path(&format!("{}.len", field_path(e)?));
        }
        if let Some(n) = e.pattern_integer() {
            return Some(LinExpr::constant(n));
        }
        match &e.kind {
            ExprKind::Bool(b) => Some(LinExpr::constant(i128::from(*b))),
            ExprKind::Call { callee, args, .. } if callee == "seq_len" && args.len() == 1 => {
                let path = field_path(&args[0])?;
                let (root, field) = path.split_once('.')?;
                if self.vectors.get(root)?.sequence != field {
                    return None;
                }
                self.path(&format!("{root}.len"))
            }
            ExprKind::Call { callee, args, .. }
                if args.len() == 1
                    && (callee == "slice.len" || self.length_reads.contains(callee)) =>
            {
                self.value(&args[0], true)
            }
            _ => self.path(&field_path(e)?),
        }
    }

    fn linear(&self, e: &Expr) -> Option<LinExpr> {
        let mut pending = vec![(e, 1)];
        let mut sum = LinExpr::constant(0);
        while let Some((part, k)) = pending.pop() {
            match &part.kind {
                ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub), l, r) => {
                    pending.push((l, k));
                    pending.push((r, if *op == BinOp::Add { k } else { -k }));
                }
                _ => sum = sum.checked_add(&self.value(part, false)?.checked_scale(k)?)?,
            }
        }
        Some(sum)
    }

    fn assume(
        &self,
        program: &Program,
        owner: &FnDecl,
        facts: &mut Facts,
        e: &Expr,
        positive: bool,
    ) {
        let mut pending: Vec<(Expr, bool, usize)> = vec![(e.clone(), positive, 0)];
        while let Some((e, positive, depth)) = pending.pop() {
            if let Some((x, zero)) = crate::invariant::nonzero_guard(&e) {
                self.compare(facts, BinOp::Ne, x, zero, positive);
                continue;
            }
            match &e.kind {
                ExprKind::UnOp(UnOp::Not, inner) => {
                    pending.push(((**inner).clone(), !positive, depth))
                }
                ExprKind::BinOp(op, l, r)
                    if (*op == BinOp::And && positive) || (*op == BinOp::Or && !positive) =>
                {
                    pending.push(((**l).clone(), positive, depth));
                    pending.push(((**r).clone(), positive, depth));
                }
                ExprKind::BinOp(op, l, r) => self.compare(facts, *op, l, r, positive),
                ExprKind::Call { callee, args, .. }
                    if depth < 4
                        && !self.values.contains_key(callee)
                        && !owner.params.iter().any(|p| p.name == *callee) =>
                {
                    if let Some(cand) = program.functions.iter().find(|cand| {
                        (cand.name == *callee || crate::cap::fn_canonical_key(cand) == *callee)
                            && (cand.crate_name == owner.crate_name || cand.crate_name.is_empty())
                            && cand.effects.is_empty()
                            && cand.requires.is_empty()
                            && cand.type_params.is_empty()
                            && cand.params.len() == args.len()
                    }) {
                        if let [Stmt {
                            kind: StmtKind::Return(body),
                            ..
                        }] = cand.body.as_slice()
                        {
                            let map: BTreeMap<&str, &Expr> = cand
                                .params
                                .iter()
                                .zip(args)
                                .map(|(p, a)| (p.name.as_str(), a))
                                .collect();
                            if let Some(body) = subst_expr(body, Substitution::Helper(&map)) {
                                pending.push((body, positive, depth + 1));
                            }
                        }
                    }
                }
                ExprKind::Var(_) | ExprKind::FieldAccess(..) => {
                    if let Some(x) = self.value(&e, false) {
                        facts.add(Formula::eq(x, LinExpr::constant(i128::from(positive))));
                    }
                }
                _ => {}
            }
        }
    }

    fn compare(&self, facts: &mut Facts, op: BinOp, l: &Expr, r: &Expr, positive: bool) {
        let (Some(a), Some(b)) = (self.linear(l), self.linear(r)) else {
            return;
        };
        let op = if positive {
            op
        } else {
            match op {
                BinOp::Le => BinOp::Gt,
                BinOp::Ge => BinOp::Lt,
                BinOp::Lt => BinOp::Ge,
                BinOp::Gt => BinOp::Le,
                BinOp::Eq => BinOp::Ne,
                BinOp::Ne => BinOp::Eq,
                _ => return,
            }
        };
        if op == BinOp::Ne {
            for (x, y) in [(&a, &b), (&b, &a)] {
                if let (Some(value), Some(name)) = (y.as_const(), crate::state::single_var(x)) {
                    facts.excluded.insert((name.to_owned(), value));
                }
            }
        } else if let Some(form) = crate::smt_bridge::comparison(op, a, b) {
            facts.add(form);
        }
    }
}

#[derive(Default)]
struct Site {
    caller: String,
    names: BTreeMap<String, String>,
    facts: Facts,
}

impl Site {
    fn project(&self, known: &Bounds) -> Facts {
        let mut out = self.facts.clone();
        if let Some(facts) = known.get(&self.caller) {
            facts.translate(&self.names, &mut out);
        }
        out
    }

    fn bind(&mut self, key: String, value: LinExpr) {
        if let Some(path) = crate::state::single_var(&value) {
            if let Some(other) = self.names.insert(path.to_owned(), key.clone()) {
                self.facts
                    .add(Formula::eq(LinExpr::var(key), LinExpr::var(other)));
            }
        } else if value.as_const().is_some() {
            self.facts.add(Formula::eq(LinExpr::var(key), value));
        }
    }
}

#[derive(Clone, Default)]
pub(super) struct Snapshot {
    locals: Locals,
    guards: Facts,
}

impl Snapshot {
    fn observe_length<'a>(
        &mut self,
        program: &Program,
        types: &word_own::TypeTable,
        owner: &FnDecl,
        stmt: &'a Stmt,
        e: &'a Expr,
    ) -> Option<(&'a str, i128)> {
        let ExprKind::Call { callee, args, .. } = &e.kind else {
            return None;
        };
        if !self.unchanged(callee) || owner.params.iter().any(|p| p.name == *callee) {
            return None;
        }
        let sig = types.sig(&owner.crate_name, callee)?;
        let target = || {
            program
                .functions
                .iter()
                .find(|f| std::ptr::eq(&f.ret_ty, sig.ret_ty))
        };
        if let StmtKind::Let { name, value, .. } | StmtKind::Assign { name, value } = &stmt.kind {
            if std::ptr::eq(value, e)
                && matches!(sig.ret_ty, Type::Struct(_) | Type::Generic { .. })
            {
                let f = target()?;
                vector_length(types, &f.crate_name, &f.ret_ty)?;
                return Some((name, length_update(f, "ret.len", None)?));
            }
        }
        let ExprKind::Var(name) = &args.first()?.kind else {
            return None;
        };
        self.locals.vectors.get(name)?;
        let p = sig.params.first()?;
        let path = format!("{}.len", p.name);
        if p.ownership == Ownership::View && args.len() == 1 && *sig.ret_ty == Type::I64 {
            if word_verify_contracts::requirements(&target()?.ensures).any(|ens| {
                matches!(&ens.kind,ExprKind::BinOp(BinOp::Eq,ret,rhs)
                    if field_path(ret).as_deref()==Some("ret") && field_path(rhs).as_ref()==Some(&path))
            }) {
                self.locals.length_reads.insert(callee.clone());
            }
        } else if p.ownership == Ownership::Inout
            && matches!(&stmt.kind,StmtKind::Expr(top) if std::ptr::eq(top,e))
        {
            let before = self.locals.path(&format!("{name}.len"))?.as_const();
            return Some((name, length_update(target()?, &path, before)?));
        }
        None
    }

    fn free_input(
        &self,
        owner: &FnDecl,
        name: &str,
        param: &Param,
        entry: &crate::facts::Facts,
    ) -> Option<usize> {
        if !self.locals.direct(name) {
            return None;
        }
        let value = self.locals.path(name)?;
        let root = crate::state::single_var(&value)?;
        if !self.unchanged(root) {
            return None;
        }
        let index = owner
            .params
            .iter()
            .position(|p| p.name == root && p.ty == param.ty)?;
        if let Some(pred) = &owner.params[index].refinement {
            let (min, max) = literal_interval(pred)?;
            let (lo, hi) = crate::interval::extract_lin_bounds(entry, &LinExpr::var(&param.name))?;
            if lo < min || hi > max {
                return None;
            }
        }
        Some(index)
    }

    pub(super) fn unchanged(&self, name: &str) -> bool {
        !self.locals.values.contains_key(name)
    }

    pub(super) fn captures(&self, params: &[Param]) -> Facts {
        let mut site = Site::default();
        for p in params {
            if p.ownership == Ownership::Inout {
                continue;
            }
            let (key, source) = match &p.ty {
                Type::Slice(_) => (format!("{}.len", p.name), format!("{}.len", p.name)),
                ty if ty.is_integer() || *ty == Type::Bool => (p.name.clone(), p.name.clone()),
                _ if self.locals.vectors.contains_key(&p.name) => (
                    format!("{}.{}", p.name, self.locals.vectors[&p.name].storage),
                    format!("{}.len", p.name),
                ),
                _ => continue,
            };
            if let Some(value) = self.locals.path(&source) {
                site.bind(key, value);
            }
        }
        self.guards.translate(&site.names, &mut site.facts);
        site.facts
    }

    fn assume_post(
        &mut self,
        program: &Program,
        owner: &FnDecl,
        types: &word_own::TypeTable,
        e: &Expr,
    ) {
        let ExprKind::Call { callee, args, .. } = &e.kind else {
            return;
        };
        if !self.unchanged(callee)
            || owner.params.iter().any(|p| p.name == *callee)
            || args
                .iter()
                .any(|a| !matches!(a.kind, ExprKind::Var(_)) && a.pattern_integer().is_none())
        {
            return;
        }
        let Some(sig) = types.sig(&owner.crate_name, callee) else {
            return;
        };
        if sig.params.len() != args.len()
            || sig.params.is_empty()
            || sig
                .params
                .iter()
                .any(|p| p.ownership == Ownership::Inout || !p.ty.is_integer())
        {
            return;
        }
        let Some(target) = program
            .functions
            .iter()
            .find(|f| std::ptr::eq(f.params.as_slice(), sig.params))
        else {
            return;
        };
        if target.ensures.is_empty() {
            return;
        }
        let map = sig
            .params
            .iter()
            .zip(args)
            .map(|(p, a)| (p.name.as_str(), a))
            .collect();
        for ens in word_verify_contracts::requirements(&target.ensures) {
            if let Some(pred) = subst_expr(ens, Substitution::Helper(&map)) {
                if let Some((x, zero)) = crate::invariant::nonzero_guard(&pred) {
                    self.locals
                        .compare(&mut self.guards, BinOp::Ne, x, zero, true);
                } else if let ExprKind::BinOp(op, l, r) = &pred.kind {
                    self.locals.compare(&mut self.guards, *op, l, r, true);
                }
            }
        }
    }

    fn merge_writes(&mut self, names: &BTreeSet<&str>, branches: [&Snapshot; 2]) {
        self.invalidate(names);
        for name in names {
            let Some(dest) = self
                .locals
                .values
                .get(*name)
                .and_then(crate::state::single_var)
            else {
                continue;
            };
            let [mut left, right] = branches.map(|branch| {
                let mut site = Site::default();
                if let Some(value) = branch.locals.path(name) {
                    site.bind(dest.to_owned(), value);
                    branch.guards.translate(&site.names, &mut site.facts);
                }
                site.facts
            });
            left.intersect(&right);
            self.guards.inequalities.extend(left.inequalities);
            self.guards.excluded.extend(left.excluded);
        }
    }

    fn invalidate(&mut self, names: &BTreeSet<&str>) {
        for name in names {
            self.locals.bind(name, None);
        }
    }
}

#[derive(Clone)]
struct LocalCallback<'a> {
    params: &'a [ClosureParam],
    writes: BTreeSet<&'a str>,
}

type Callbacks<'a> = BTreeMap<&'a str, LocalCallback<'a>>;

fn call_writes<'a>(
    program: &Program,
    f: &FnDecl,
    types: &word_own::TypeTable,
    callbacks: &Callbacks<'a>,
    e: &'a Expr,
    mut write: impl FnMut(&'a str),
) {
    let callback;
    let (receiver, args, params, unknown) = match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            if let Some(local) = callbacks.get(callee.as_str()) {
                local.writes.iter().copied().for_each(&mut write);
                for (param, arg) in local.params.iter().zip(args) {
                    if param.ownership == Ownership::Inout {
                        if let Some(root) = crate::summary::place_root_var(arg) {
                            write(root);
                        }
                    }
                }
                return;
            }
            callback = super::parameter_signature(f, callee);
            let params = callback
                .as_ref()
                .map(|sig| sig.params.as_slice())
                .or_else(|| types.sig(&f.crate_name, callee).map(|sig| sig.params));
            (
                None,
                args,
                params,
                word_hir::IntrinsicKind::from_name(callee) == word_hir::IntrinsicKind::Other,
            )
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            let mut methods = program.functions.iter().filter(|m| {
                m.method_name.as_ref() == Some(method) && m.params.len() == args.len() + 1
            });
            let params = methods
                .next()
                .filter(|_| methods.next().is_none())
                .map(|m| m.params.as_slice());
            (Some(receiver.as_ref()), args, params, true)
        }
        _ => return,
    };
    for (i, arg) in receiver.into_iter().chain(args).enumerate() {
        let Some(root) = crate::summary::place_root_var(arg) else {
            continue;
        };
        if let Some(local) = callbacks.get(root) {
            local.writes.iter().copied().for_each(&mut write);
        }
        if params
            .and_then(|ps| ps.get(i))
            .map_or(unknown, |p| p.ownership == Ownership::Inout)
        {
            write(root);
        }
    }
}

enum WriteNode<'a> {
    Block(Option<&'a str>, &'a [Stmt]),
    Stmt(&'a Stmt),
    Expr(&'a Expr),
    Bind(&'a str),
    Restore(usize),
}

fn writes_in<'a>(
    program: &Program,
    f: &FnDecl,
    types: &word_own::TypeTable,
    callbacks: &Callbacks<'a>,
    mut pending: Vec<WriteNode<'a>>,
) -> BTreeSet<&'a str> {
    use WriteNode::*;
    let mut writes = BTreeSet::new();
    let mut bound = Vec::new();
    while let Some(node) = pending.pop() {
        let mut write = |name| {
            if !bound.contains(&name) {
                writes.insert(name);
            }
        };
        match node {
            Bind(name) => bound.push(name),
            Restore(mark) => bound.truncate(mark),
            Block(binding, body) => {
                pending.push(Restore(bound.len()));
                bound.extend(binding);
                pending.extend(body.iter().rev().map(Stmt));
            }
            Stmt(stmt) => {
                match &stmt.kind {
                    StmtKind::Assign { name, .. }
                    | StmtKind::FieldAssign { target: name, .. }
                    | StmtKind::IndexAssign { array: name, .. }
                    | StmtKind::GhostLet {
                        name, update: true, ..
                    } => write(name.as_str()),
                    StmtKind::PlaceAssign { target, .. } => {
                        if let Some(root) = crate::summary::place_root_var(target) {
                            write(root);
                        }
                    }
                    StmtKind::Let { name, .. }
                    | StmtKind::LetMatch { name, .. }
                    | StmtKind::GhostLet { name, .. } => pending.push(Bind(name)),
                    _ => {}
                }
                match &stmt.kind {
                    StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                        pending.extend(arms.iter().map(|a| Block(a.binding.as_deref(), &a.body)));
                    }
                    _ => pending.extend(
                        word_cap::items::child_blocks(stmt)
                            .into_iter()
                            .map(|b| Block(None, b)),
                    ),
                }
                word_cap::items::for_each_stmt_expr(stmt, &mut |e| pending.push(Expr(e)));
            }
            Expr(e) => match &e.kind {
                ExprKind::Closure(c) => {
                    pending.push(Restore(bound.len()));
                    bound.extend(c.params.iter().map(|p| p.name.as_str()));
                    match &c.body {
                        ClosureBody::Block(body) => pending.push(Block(None, body)),
                        ClosureBody::Expr(value) => pending.push(Expr(value)),
                    }
                }
                ExprKind::IfExpr {
                    cond,
                    then_body,
                    else_body,
                } => {
                    pending.extend([Expr(cond), Block(None, then_body), Block(None, else_body)]);
                }
                ExprKind::MatchExpr { scrutinee, arms } => {
                    pending.push(Expr(scrutinee));
                    pending.extend(arms.iter().map(|a| Block(a.binding.as_deref(), &a.body)));
                }
                _ => {
                    call_writes(program, f, types, callbacks, e, write);
                    pending.extend(crate::own::children(e).into_iter().map(Expr));
                }
            },
        }
    }
    writes
}

pub(crate) fn affine_measure(
    expr: &Expr,
    leaf: impl Fn(&Expr) -> Option<LinExpr>,
) -> Option<LinExpr> {
    let mut pending = vec![(expr, false)];
    let mut values: Vec<LinExpr> = Vec::new();
    while let Some((part, ready)) = pending.pop() {
        match &part.kind {
            ExprKind::UnOp(UnOp::Neg, arg) if !ready => {
                pending.extend([(part, true), (arg, false)]);
            }
            ExprKind::UnOp(UnOp::Neg, _) => {
                let value = values.pop()?.checked_scale(-1)?;
                values.push(value);
            }
            ExprKind::BinOp(BinOp::Add | BinOp::Sub | BinOp::Mul, a, b) if !ready => {
                pending.extend([(part, true), (b, false), (a, false)]);
            }
            ExprKind::BinOp(op, _, _) if ready => {
                let b = values.pop()?;
                let a = values.pop()?;
                values.push(match op {
                    BinOp::Add => a.checked_add(&b)?,
                    BinOp::Sub => a.checked_sub(&b)?,
                    BinOp::Mul => match a.as_const() {
                        Some(k) => b.checked_scale(k)?,
                        None => a.checked_scale(b.as_const()?)?,
                    },
                    _ => return None,
                });
            }
            _ => values.push(leaf(part)?),
        }
    }
    values.pop()
}

pub(crate) fn entry_bounds(program: &Program, f: &FnDecl, expr: &Expr) -> Option<(i128, i128)> {
    let snapshot = entry_snapshot(program, f, None);
    let measure = affine_measure(expr, |e| snapshot.locals.value(e, false))?;
    let mut facts = crate::facts::Facts::default();
    facts.extend(snapshot.guards.formulas(|name| Some(LinExpr::var(name))));
    for param in &f.params {
        let (value, lo, hi) = match &param.ty {
            Type::Slice(_) => (
                LinExpr::var(format!("{}.len", param.name)),
                0,
                crate::MAX_SLICE_LEN,
            ),
            Type::Array(_, n) => (
                LinExpr::var(format!("{}.len", param.name)),
                *n as i128,
                *n as i128,
            ),
            ty => {
                let Some((lo, hi)) = ty.int_bounds() else {
                    continue;
                };
                (LinExpr::var(&param.name), lo, hi)
            }
        };
        facts.push(Formula::ge(value.clone(), LinExpr::constant(lo)));
        facts.push(Formula::le(value, LinExpr::constant(hi)));
    }
    crate::interval::extract_lin_bounds(&facts, &measure)
}

fn entry_snapshot(program: &Program, f: &FnDecl, types: Option<&word_own::TypeTable>) -> Snapshot {
    let mut entry = Snapshot::default();
    if let Some(types) = types {
        for p in &f.params {
            if let Some(path) = vector_length(types, &f.crate_name, &p.ty) {
                entry.locals.vectors.insert(p.name.clone(), path);
            }
        }
    }
    for req in &f.requires {
        entry
            .locals
            .assume(program, f, &mut entry.guards, req, true);
    }
    for p in &f.params {
        if let Some(ref pred) = p.refinement {
            let target = Expr {
                span: p.span,
                kind: ExprKind::Var(p.name.clone()),
            };
            if let Some(pred) = subst_expr(pred, Substitution::Predicate(&target)) {
                entry
                    .locals
                    .assume(program, f, &mut entry.guards, &pred, true);
            }
        }
    }
    entry
}

pub(super) fn walk_sites<'a>(
    program: &Program,
    types: &word_own::TypeTable,
    f: &'a FnDecl,
    binding: impl FnMut(&'a str, &Type, &Snapshot),
    visit: impl FnMut(&'a Expr, &Snapshot),
) {
    visit_sites(false, program, types, f, binding, visit);
}

fn visit_sites<'a>(
    straight_line: bool,
    program: &Program,
    types: &word_own::TypeTable,
    f: &'a FnDecl,
    mut binding: impl FnMut(&'a str, &Type, &Snapshot),
    mut visit: impl FnMut(&'a Expr, &Snapshot),
) {
    enum Work<'a> {
        Block(&'a [Stmt], Snapshot, Callbacks<'a>, Option<&'a [Stmt]>),
        Join(
            &'a [Stmt],
            Snapshot,
            Callbacks<'a>,
            Option<&'a [Stmt]>,
            BTreeSet<&'a str>,
        ),
    }
    use Work::*;
    let entry = entry_snapshot(program, f, Some(types));
    let mut blocks = vec![Block(&f.body, entry, Callbacks::new(), None)];
    let mut exits = Vec::new();
    'work: while let Some(work) = blocks.pop() {
        let (block, mut state, mut callbacks, save) = match work {
            Block(block, state, callbacks, save) => (block, state, callbacks, save),
            Join(rest, mut state, callbacks, save, writes) => {
                let right = exits.pop().unwrap();
                let left = exits.pop().unwrap();
                state.merge_writes(&writes, [&left, &right]);
                (rest, state, callbacks, save)
            }
        };
        for (position, stmt) in block.iter().enumerate() {
            if straight_line
                && matches!(
                    stmt.kind,
                    StmtKind::If { .. }
                        | StmtKind::While { .. }
                        | StmtKind::Match { .. }
                        | StmtKind::LetMatch { .. }
                        | StmtKind::Break
                        | StmtKind::Continue
                )
            {
                return;
            }
            let children = word_cap::items::child_blocks(stmt);
            let writes = if children.is_empty() {
                BTreeSet::new()
            } else {
                writes_in(program, f, types, &callbacks, vec![WriteNode::Stmt(stmt)])
            };
            if matches!(stmt.kind, StmtKind::While { .. }) {
                state.invalidate(&writes);
            }
            let mut pending = Vec::new();
            word_cap::items::for_each_stmt_expr(stmt, &mut |e| pending.push(e));
            match &stmt.kind {
                StmtKind::GhostLet { value, .. } => pending.push(value),
                StmtKind::While {
                    invariants,
                    decreases,
                    ..
                } => {
                    pending.extend(invariants);
                    pending.extend(decreases);
                }
                StmtKind::Let { refinement, .. } | StmtKind::LetMatch { refinement, .. } => {
                    pending.extend(refinement)
                }
                _ => {}
            }
            enum Step<'a> {
                Eval(&'a Expr),
                Call(&'a Expr),
                Branches(Vec<(Option<&'a str>, &'a [Stmt])>),
            }
            use Step::*;
            let mut pending: Vec<_> = pending.into_iter().rev().map(Eval).collect();
            let mut length = None;
            let version_before_exprs = state.locals.version;
            while let Some(step) = pending.pop() {
                match step {
                    Eval(e) => match &e.kind {
                        ExprKind::IfExpr { .. }
                        | ExprKind::MatchExpr { .. }
                        | ExprKind::Try(_)
                        | ExprKind::BinOp(BinOp::And | BinOp::Or, ..)
                            if straight_line =>
                        {
                            return
                        }
                        ExprKind::Closure(c) => {
                            visit(e, &state);
                            let effects =
                                writes_in(program, f, types, &callbacks, vec![WriteNode::Expr(e)]);
                            state.invalidate(&effects);
                            if let StmtKind::Let { name, value, .. } = &stmt.kind {
                                if std::ptr::eq(value, e) {
                                    callbacks.insert(
                                        name,
                                        LocalCallback {
                                            params: &c.params,
                                            writes: effects,
                                        },
                                    );
                                }
                            }
                        }
                        ExprKind::IfExpr {
                            cond,
                            then_body,
                            else_body,
                        } => {
                            pending.push(Branches(vec![(None, then_body), (None, else_body)]));
                            pending.push(Eval(cond));
                        }
                        ExprKind::MatchExpr { scrutinee, arms } => {
                            pending.push(Branches(
                                arms.iter()
                                    .map(|a| (a.binding.as_deref(), a.body.as_slice()))
                                    .collect(),
                            ));
                            pending.push(Eval(scrutinee));
                        }
                        _ => {
                            if matches!(e.kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. })
                            {
                                pending.push(Call(e));
                            }
                            pending.extend(crate::own::children(e).into_iter().rev().map(Eval));
                        }
                    },
                    Call(e) => {
                        length = state.observe_length(program, types, f, stmt, e).or(length);
                        call_writes(program, f, types, &callbacks, e, |name| {
                            state.locals.bind(name, None)
                        });
                        visit(e, &state);
                        if straight_line {
                            return;
                        }
                    }
                    Branches(branches) => {
                        let mut roots = Vec::new();
                        for (binding, body) in branches {
                            let mut branch = state.clone();
                            if let Some(name) = binding {
                                branch.locals.bind(name, None);
                            }
                            blocks.push(Block(body, branch, callbacks.clone(), None));
                            roots.push(WriteNode::Block(binding, body));
                        }
                        state.invalidate(&writes_in(program, f, types, &callbacks, roots));
                    }
                }
            }
            if let StmtKind::Let { name, value, .. } = &stmt.kind {
                if !matches!(value.kind, ExprKind::Closure(_)) {
                    callbacks.remove(name.as_str());
                }
            }
            match &stmt.kind {
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } if state.locals.version == version_before_exprs => {
                    let branches =
                        [(then_body, true), (else_body, false)].map(|(body, positive)| {
                            let mut branch = state.clone();
                            branch.guards.unreachable |=
                                matches!(cond.kind, ExprKind::Bool(b) if b != positive);
                            branch
                                .locals
                                .assume(program, f, &mut branch.guards, cond, positive);
                            Block(
                                body,
                                branch,
                                callbacks.clone(),
                                (!writes.is_empty()).then_some(body.as_slice()),
                            )
                        });
                    for (body, positive) in [(then_body, false), (else_body, true)] {
                        if body.last().is_some_and(|s| match &s.kind {
                            StmtKind::Return(_) => true,
                            StmtKind::Expr(e) => crate::borrow::diverges(e),
                            _ => false,
                        }) {
                            state
                                .locals
                                .assume(program, f, &mut state.guards, cond, positive);
                        }
                    }
                    if !writes.is_empty() {
                        blocks.push(Join(&block[position + 1..], state, callbacks, save, writes));
                        blocks.extend(branches);
                        continue 'work;
                    }
                    blocks.extend(branches);
                }
                StmtKind::Match { arms, .. } | StmtKind::LetMatch { arms, .. } => {
                    for arm in arms {
                        let mut branch = state.clone();
                        if let Some(name) = &arm.binding {
                            branch.locals.bind(name, None);
                        }
                        blocks.push(Block(&arm.body, branch, callbacks.clone(), None));
                    }
                }
                _ => blocks.extend(
                    children
                        .into_iter()
                        .map(|b| Block(b, state.clone(), callbacks.clone(), None)),
                ),
            }
            state.invalidate(&writes);
            if state.locals.version == version_before_exprs {
                if let StmtKind::Expr(e)
                | StmtKind::Let { value: e, .. }
                | StmtKind::Assign { value: e, .. } = &stmt.kind
                {
                    state.assume_post(program, f, types, e);
                }
            }
            match &stmt.kind {
                StmtKind::Let {
                    name,
                    value,
                    refinement,
                    ..
                } => {
                    let direct = refinement.is_none()
                        && !name.starts_with("__shadow_")
                        && state.unchanged(name)
                        && !f.params.iter().any(|p| p.name == *name)
                        && matches!(&value.kind, ExprKind::Var(input) if state.locals.direct(input));
                    state.locals.bind(name, Some(value));
                    if direct {
                        state.locals.aliases.insert(name.clone());
                    }
                }
                StmtKind::GhostLet { name, value, .. } | StmtKind::Assign { name, value } => {
                    state.locals.bind(name, Some(value))
                }
                StmtKind::LetMatch { name, .. }
                | StmtKind::FieldAssign { target: name, .. }
                | StmtKind::IndexAssign { array: name, .. } => state.locals.bind(name, None),
                StmtKind::PlaceAssign { target, .. } => {
                    if let Some(root) = crate::summary::place_root_var(target) {
                        state.locals.bind(root, None);
                    }
                }
                _ => {}
            }
            if let Some((name, n)) = length {
                state
                    .locals
                    .values
                    .insert(format!("{name}.len"), LinExpr::constant(n));
            }
            if let StmtKind::Let { name, ty, .. } | StmtKind::GhostLet { name, ty, .. } = &stmt.kind
            {
                state.locals.vectors.remove(name);
                if let Some(path) = vector_length(types, &f.crate_name, ty) {
                    state.locals.vectors.insert(name.clone(), path);
                }
                binding(name, ty, &state);
            }
            if straight_line && matches!(stmt.kind, StmtKind::Return(_)) {
                return;
            }
        }
        if let Some(scope) = save {
            for stmt in scope {
                if let StmtKind::Let { name, .. }
                | StmtKind::LetMatch { name, .. }
                | StmtKind::GhostLet {
                    name,
                    update: false,
                    ..
                } = &stmt.kind
                {
                    state.locals.bind(name, None);
                }
            }
            exits.push(state);
        }
    }
}

pub(crate) fn collect(
    program: &Program,
    view: &HirView<'_>,
    types: &word_own::TypeTable,
) -> Bounds {
    if !program
        .functions
        .iter()
        .any(|f| is_closure_body_name(&f.name))
    {
        return Bounds::new();
    }
    let mut incoming = BTreeMap::<String, Vec<Site>>::new();
    let mut created = BTreeMap::<String, Vec<Site>>::new();
    for f in &program.functions {
        let mut previous = None;
        walk_sites(
            program,
            types,
            f,
            |slot, ty, state| {
                let Some((name, index)) = slot.rsplit_once("_slot_") else {
                    return;
                };
                if !is_closure_body_name(name) {
                    return;
                }
                let Some(sig) = view.sig_named(&f.crate_name, name) else {
                    return;
                };
                let Ok(index) = index.parse::<usize>() else {
                    return;
                };
                let Some(p) = sig.params.get(index) else {
                    return;
                };
                let Some((key, length)) = capture_key(types, &sig, p) else {
                    return;
                };
                let sites = created.entry(fn_canonical_key(&sig)).or_default();
                if previous.is_none_or(|(target, last)| name != target || index <= last) {
                    sites.push(Site {
                        caller: fn_canonical_key(f),
                        ..Site::default()
                    });
                }
                previous = Some((name, index));
                let site = sites.last_mut().unwrap();
                let suffix = if length && !ty.is_integer() {
                    ".len"
                } else {
                    ""
                };
                if let Some(value) = state.locals.path(&format!("{slot}{suffix}")) {
                    site.bind(key, value);
                }
                state.guards.translate(&site.names, &mut site.facts);
            },
            |e, state| {
                let ExprKind::Call { callee, args, .. } = &e.kind else {
                    return;
                };
                if !state.unchanged(callee) || f.params.iter().any(|p| p.name == *callee) {
                    return;
                }
                let Some(sig) = view.sig_named(&f.crate_name, callee) else {
                    return;
                };
                if !is_closure_body_name(&sig.name) && !is_static_instance_name(&sig.name) {
                    return;
                }
                let mut site = Site {
                    caller: fn_canonical_key(f),
                    ..Site::default()
                };
                for (param, arg) in sig.params.iter().zip(args) {
                    let Some((key, length)) = capture_key(types, &sig, param) else {
                        continue;
                    };
                    if let Some(value) = state.locals.value(arg, length) {
                        if let Some(root) =
                            crate::state::single_var(&value).and_then(|v| v.strip_suffix(".len"))
                        {
                            if let Some(path) = state.locals.vectors.get(root) {
                                site.names
                                    .insert(format!("{root}.{}", path.storage), key.clone());
                            }
                        }
                        site.bind(key, value);
                    }
                }
                state.guards.translate(&site.names, &mut site.facts);
                incoming
                    .entry(fn_canonical_key(&sig))
                    .or_default()
                    .push(site);
            },
        );
    }
    for (key, sites) in created {
        incoming.entry(key).or_insert(sites);
    }
    let mut known = Bounds::new();
    loop {
        let mut next = Bounds::new();
        for (key, sites) in &incoming {
            let mut common = sites[0].project(&known);
            for site in &sites[1..] {
                common.intersect(&site.project(&known));
            }
            if common != Facts::default() {
                next.insert(key.clone(), common);
            }
        }
        if known == next {
            for sig in &program.functions {
                if let Some(update) = super::updates::capture_update(sig) {
                    let key = fn_canonical_key(sig);
                    known.entry(key).or_default().update = Some(update.fingerprint());
                }
            }
            return known;
        }
        known = next;
    }
}

#[derive(Clone, Copy)]
enum Substitution<'a> {
    Helper(&'a BTreeMap<&'a str, &'a Expr>),
    Predicate(&'a Expr),
    Range(&'a Expr),
}

fn subst_expr(e: &Expr, scope: Substitution<'_>) -> Option<Expr> {
    use Substitution::*;
    let mut out = e.clone();
    let mut pending = vec![(&mut out, scope)];
    while let Some((expr, scope)) = pending.pop() {
        let scope = match (scope, &expr.kind) {
            (Helper(map), ExprKind::Var(name)) => {
                *expr = (*map.get(name.as_str())?).clone();
                continue;
            }
            (Predicate(target), ExprKind::Var(name)) if name == "v" => {
                *expr = target.clone();
                continue;
            }
            (Range(target), ExprKind::RefSubject(_)) => {
                *expr = target.clone();
                continue;
            }
            (Predicate(target), _) if expr.range_spec().is_some() => Range(target),
            _ => scope,
        };
        match &mut expr.kind {
            ExprKind::UnOp(_, inner) | ExprKind::FieldAccess(inner, _) => {
                pending.push((inner, scope));
            }
            ExprKind::BinOp(_, l, r) => {
                pending.push((l, scope));
                pending.push((r, scope));
            }
            ExprKind::Call { args, .. } => {
                pending.extend(args.iter_mut().map(|arg| (arg, scope)));
            }
            ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
            | ExprKind::Float(_) => {}
            _ if matches!(scope, Helper(_)) => return None,
            _ => {}
        }
    }
    Some(out)
}
