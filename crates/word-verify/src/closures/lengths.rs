use crate::{fn_canonical_key, hir_view::HirView, summary::field_path};
use std::collections::{BTreeMap, BTreeSet};
use word_ast::*;
use word_smt::{Formula, LinExpr};

pub(crate) type Bounds = BTreeMap<String, Facts>;
type Coefficients = BTreeMap<String, i128>;

#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct Facts {
    inequalities: BTreeMap<Coefficients, i128>,
    nonzero: BTreeSet<String>,
}

impl Facts {
    fn add(&mut self, form: Formula) {
        match form {
            Formula::Le(lin) if !lin.coeffs.is_empty() => {
                if lin.constant > 0 && lin.coeffs.len() == 1 {
                    self.nonzero.extend(lin.coeffs.keys().cloned());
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
        self.inequalities.retain(|terms, constant| {
            if let Some(c) = other.inequalities.get(terms) {
                *constant = (*constant).min(*c);
                true
            } else {
                false
            }
        });
        self.nonzero.retain(|name| other.nonzero.contains(name));
    }

    fn translate(&self, names: &BTreeMap<String, String>, out: &mut Self) {
        for (terms, &constant) in &self.inequalities {
            let coeffs = terms
                .iter()
                .map(|(k, v)| Some((names.get(k)?.clone(), *v)))
                .collect::<Option<BTreeMap<_, _>>>();
            if let Some(coeffs) = coeffs {
                out.add(Formula::Le(LinExpr { coeffs, constant }));
            }
        }
        out.nonzero
            .extend(self.nonzero.iter().filter_map(|n| names.get(n)).cloned());
    }

    pub(crate) fn formulas(&self, lookup: impl Fn(&str) -> Option<LinExpr>) -> Vec<Formula> {
        let mut forms = Vec::new();
        for (terms, &constant) in &self.inequalities {
            let lin = terms
                .iter()
                .try_fold(LinExpr::constant(constant), |sum, (name, k)| {
                    sum.checked_add(&lookup(name)?.checked_scale(*k)?)
                });
            forms.push(lin.map_or(Formula::False, Formula::Le));
        }
        for name in &self.nonzero {
            if self
                .inequalities
                .iter()
                .any(|(terms, c)| *c > 0 && terms.len() == 1 && terms.contains_key(name))
            {
                continue;
            }
            forms.push(
                lookup(name).map_or(Formula::False, |x| Formula::ne(x, LinExpr::constant(0))),
            );
        }
        forms
    }

    pub(crate) fn hash(&self, h: &mut word_hash::DomainHasher) {
        h.write_tag("CaptureFacts");
        h.write_u64(self.inequalities.len() as u64);
        for (terms, c) in &self.inequalities {
            h.write_u64(terms.len() as u64);
            for (name, k) in terms {
                h.write_str(name);
                h.write_bytes(&k.to_le_bytes());
            }
            h.write_bytes(&c.to_le_bytes());
        }
        h.write_u64(self.nonzero.len() as u64);
        for name in &self.nonzero {
            h.write_str(name);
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

fn scalar_capture(f: &FnDecl, p: &Param) -> bool {
    f.mono_origin.is_some()
        && (p.ty.is_integer() || p.ty == Type::Bool)
        && p.ownership != Ownership::Inout
        && (is_closure_body_name(&f.name) && p.name.starts_with("__capture_")
            || is_static_instance_name(&f.name) && p.name.starts_with("__env_"))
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

#[derive(Default)]
struct Locals<'a> {
    values: BTreeMap<&'a str, &'a Expr>,
    unstable: BTreeSet<&'a str>,
}

impl<'a> Locals<'a> {
    fn new(f: &'a FnDecl, view: &HirView<'_>) -> Self {
        let mut names: BTreeSet<_> = f.params.iter().map(|p| p.name.as_str()).collect();
        let mut locals = Self::default();
        let mut blocks = vec![f.body.as_slice()];
        let mut exprs = Vec::new();
        while let Some(block) = blocks.pop() {
            for stmt in block {
                blocks.extend(word_cap::items::child_blocks(stmt));
                word_cap::items::for_each_stmt_expr(stmt, &mut |e| exprs.push(e));
                if let StmtKind::LetMatch { arms, .. } | StmtKind::Match { arms, .. } = &stmt.kind {
                    locals
                        .unstable
                        .extend(arms.iter().filter_map(|arm| arm.binding.as_deref()));
                }
                match &stmt.kind {
                    StmtKind::Let { name, value, .. } => {
                        if !names.insert(name) {
                            locals.unstable.insert(name);
                        }
                        locals.values.insert(name, value);
                    }
                    StmtKind::Assign { name, .. }
                    | StmtKind::LetMatch { name, .. }
                    | StmtKind::FieldAssign { target: name, .. } => {
                        locals.unstable.insert(name);
                    }
                    _ => {}
                }
            }
        }
        while let Some(e) = exprs.pop() {
            exprs.extend(crate::own::children(e));
            if let ExprKind::Call { callee, args, .. } = &e.kind {
                if let Some(sig) = view.sig_named(&f.crate_name, callee) {
                    for (arg, param) in args.iter().zip(&sig.params) {
                        if param.ownership == Ownership::Inout {
                            if let Some(root) = crate::summary::place_root_var(arg) {
                                locals.unstable.insert(root);
                            }
                        }
                    }
                }
            }
        }
        locals
    }

    fn value(&self, e: &Expr, length: bool) -> Option<LinExpr> {
        let mut current = e;
        let mut length = length;
        for _ in 0..=self.values.len() {
            if length {
                if let Some(n) = literal_length(current) {
                    return Some(LinExpr::constant(n));
                }
            } else {
                if let Some(n) = current.pattern_integer() {
                    return Some(LinExpr::constant(n));
                }
                match &current.kind {
                    ExprKind::Bool(b) => return Some(LinExpr::constant(i128::from(*b))),
                    ExprKind::Call { callee, args, .. }
                        if callee == "slice.len" && args.len() == 1 =>
                    {
                        current = &args[0];
                        length = true;
                    }
                    _ => {}
                }
            }
            let path = field_path(current)?;
            let base = if let Some(base) = path.strip_suffix(".len").filter(|_| !length) {
                length = true;
                base
            } else {
                path.as_str()
            };
            if self.unstable.contains(base.split('.').next()?) {
                return None;
            }
            let Some(value) = self.values.get(base).filter(|v| {
                matches!(
                    v.kind,
                    ExprKind::Var(_) | ExprKind::FieldAccess(..) | ExprKind::Bool(_)
                ) || v.pattern_integer().is_some()
                    || length && literal_length(v).is_some()
                    || matches!(&v.kind, ExprKind::Call { callee, .. } if callee == "slice.len")
            }) else {
                return Some(LinExpr::var(if length {
                    format!("{base}.len")
                } else {
                    path
                }));
            };
            current = value;
        }
        None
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
        crate_name: &str,
        facts: &mut Facts,
        e: &Expr,
        positive: bool,
    ) {
        let mut pending: Vec<(Expr, bool, usize)> = vec![(e.clone(), positive, 0)];
        while let Some((e, positive, depth)) = pending.pop() {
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
                ExprKind::Call { callee, args, .. } if depth < 4 => {
                    if let Some(cand) = program.functions.iter().find(|cand| {
                        (cand.name == *callee || crate::cap::fn_canonical_key(cand) == *callee)
                            && (cand.crate_name == crate_name || cand.crate_name.is_empty())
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
                            pending.push((subst_expr(body, &map), positive, depth + 1));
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
                if y.as_const() == Some(0) {
                    if let Some(name) = crate::state::single_var(x) {
                        facts.nonzero.insert(name.to_owned());
                    }
                }
            }
        } else if let Some(form) = crate::smt_bridge::comparison(op, a, b) {
            facts.add(form);
        }
    }
}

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
}

pub(crate) fn collect(program: &Program, view: &HirView<'_>) -> Bounds {
    if !program
        .functions
        .iter()
        .any(|f| is_closure_body_name(&f.name))
    {
        return Bounds::new();
    }
    let mut incoming = BTreeMap::<String, Vec<Site>>::new();
    for f in &program.functions {
        let locals = Locals::new(f, view);
        let mut entry = Facts::default();
        for req in &f.requires {
            locals.assume(program, &f.crate_name, &mut entry, req, true);
        }
        for p in &f.params {
            if let Some(ref pred) = p.refinement {
                let target = Expr {
                    span: p.span,
                    kind: ExprKind::Var(p.name.clone()),
                };
                locals.assume(
                    program,
                    &f.crate_name,
                    &mut entry,
                    &subst_subject(pred, &target),
                    true,
                );
            }
        }
        let mut blocks = vec![(f.body.as_slice(), entry)];
        while let Some((block, mut guards)) = blocks.pop() {
            for stmt in block {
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
                while let Some(e) = pending.pop() {
                    pending.extend(crate::own::children(e));
                    let ExprKind::Call { callee, args, .. } = &e.kind else {
                        continue;
                    };
                    let Some(sig) = view.sig_named(&f.crate_name, callee) else {
                        continue;
                    };
                    if !is_closure_body_name(&sig.name) && !is_static_instance_name(&sig.name) {
                        continue;
                    }
                    let mut site = Site {
                        caller: fn_canonical_key(f),
                        names: BTreeMap::new(),
                        facts: Facts::default(),
                    };
                    for (param, arg) in sig.params.iter().zip(args) {
                        let length = captured(&sig, param);
                        if !length && !scalar_capture(&sig, param) {
                            continue;
                        }
                        let key = if length {
                            format!("{}.len", param.name)
                        } else {
                            param.name.clone()
                        };
                        let Some(value) = locals.value(arg, length) else {
                            continue;
                        };
                        if let Some(path) = crate::state::single_var(&value) {
                            if let Some(other) = site.names.insert(path.to_owned(), key.clone()) {
                                site.facts
                                    .add(Formula::eq(LinExpr::var(key), LinExpr::var(other)));
                            }
                        } else if value.as_const().is_some() {
                            site.facts.add(Formula::eq(LinExpr::var(key), value));
                        }
                    }
                    guards.translate(&site.names, &mut site.facts);
                    incoming
                        .entry(fn_canonical_key(&sig))
                        .or_default()
                        .push(site);
                }
                if let StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } = &stmt.kind
                {
                    for (body, positive) in [(then_body, true), (else_body, false)] {
                        let mut branch = guards.clone();
                        locals.assume(program, &f.crate_name, &mut branch, cond, positive);
                        blocks.push((body, branch));
                    }
                    for (body, positive) in [(then_body, false), (else_body, true)] {
                        if body
                            .last()
                            .is_some_and(|s| matches!(s.kind, StmtKind::Return(_)))
                        {
                            locals.assume(program, &f.crate_name, &mut guards, cond, positive);
                        }
                    }
                } else {
                    blocks.extend(
                        word_cap::items::child_blocks(stmt)
                            .into_iter()
                            .map(|b| (b, guards.clone())),
                    );
                }
            }
        }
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
            return known;
        }
        known = next;
    }
}

fn subst_expr(e: &Expr, map: &BTreeMap<&str, &Expr>) -> Expr {
    let kind = match &e.kind {
        ExprKind::Var(name) => {
            if let Some(rep) = map.get(name.as_str()) {
                return (*rep).clone();
            }
            e.kind.clone()
        }
        ExprKind::UnOp(op, inner) => ExprKind::UnOp(*op, Box::new(subst_expr(inner, map))),
        ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
            *op,
            Box::new(subst_expr(l, map)),
            Box::new(subst_expr(r, map)),
        ),
        ExprKind::FieldAccess(base, field) => {
            ExprKind::FieldAccess(Box::new(subst_expr(base, map)), field.clone())
        }
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => ExprKind::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| subst_expr(a, map)).collect(),
            type_args: type_args.clone(),
        },
        _ => e.kind.clone(),
    };
    Expr { span: e.span, kind }
}

fn subst_subject(e: &Expr, target: &Expr) -> Expr {
    let kind = match &e.kind {
        ExprKind::RefSubject(_) => return target.clone(),
        ExprKind::UnOp(op, inner) => ExprKind::UnOp(*op, Box::new(subst_subject(inner, target))),
        ExprKind::BinOp(op, l, r) => ExprKind::BinOp(
            *op,
            Box::new(subst_subject(l, target)),
            Box::new(subst_subject(r, target)),
        ),
        ExprKind::FieldAccess(base, field) => {
            ExprKind::FieldAccess(Box::new(subst_subject(base, target)), field.clone())
        }
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => ExprKind::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| subst_subject(a, target)).collect(),
            type_args: type_args.clone(),
        },
        _ => e.kind.clone(),
    };
    Expr { span: e.span, kind }
}
