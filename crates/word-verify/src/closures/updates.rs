use crate::array_ssa::{element_key, MAX_PER_KEY_LEN};
use crate::quantified::cells;
use crate::state::{ExprInfo, VerifyState};
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::*;
use word_hir::{HirCallTarget, HirExpr, HirExprKind, HirVarRef};
use word_smt::{Formula, LinExpr};

#[derive(Debug)]
enum CaptureReturn {
    Unit,
    Target(usize),
    Constant(i128),
}

struct Write<'a> {
    target: usize,
    guard: Option<&'a Expr>,
    index: Option<&'a Expr>,
    value: &'a Expr,
}

pub(super) struct Update<'a> {
    captures: usize,
    writes: Vec<Write<'a>>,
    returned: CaptureReturn,
}

impl Update<'_> {
    pub(super) fn fingerprint(&self) -> String {
        let writes: Vec<_> = self
            .writes
            .iter()
            .map(|w| {
                (
                    w.target,
                    w.guard.map(Expr::to_source),
                    w.index.map(Expr::to_source),
                    w.value.to_source(),
                )
            })
            .collect();
        format!("{} {writes:?} {:?}", self.captures, self.returned)
    }
}

fn scalar(e: &Expr, sig: &FnDecl) -> bool {
    match &e.kind {
        ExprKind::Int(_) => true,
        ExprKind::Var(name) => sig
            .params
            .iter()
            .any(|p| p.name == *name && p.ty == Type::I64),
        ExprKind::UnOp(UnOp::Neg, arg) => scalar(arg, sig),
        ExprKind::BinOp(BinOp::Add | BinOp::Sub | BinOp::Mul, a, b) => {
            scalar(a, sig) && scalar(b, sig)
        }
        ExprKind::Call { callee, args, .. } => {
            crate::numeric::wrapping_op(callee).is_some()
                && args.len() == 2
                && args.iter().all(|a| scalar(a, sig))
        }
        _ => false,
    }
}

fn simple_guard(e: &Expr, sig: &FnDecl) -> bool {
    match &e.kind {
        ExprKind::BinOp(BinOp::And | BinOp::Or, a, b) => {
            simple_guard(a, sig) && simple_guard(b, sig)
        }
        ExprKind::BinOp(op, a, b) if crate::numeric::is_comparison(*op) => {
            scalar(a, sig) && scalar(b, sig)
        }
        _ => false,
    }
}

fn cell_update<'a>(
    value: &'a Expr,
    index: &Expr,
    sig: &FnDecl,
    target: usize,
) -> Option<(BinOp, bool, &'a Expr)> {
    let (op, wrapping, lhs, rhs) = match &value.kind {
        ExprKind::Call { callee, args, .. } => {
            let [a, b] = args.as_slice() else {
                return None;
            };
            (crate::numeric::wrapping_op(callee)?, true, a, b)
        }
        ExprKind::BinOp(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), a, b) => {
            (*op, false, a.as_ref(), b.as_ref())
        }
        _ => return None,
    };
    let ExprKind::Index(base, at) = &lhs.kind else {
        return None;
    };
    (matches!(&base.kind,ExprKind::Var(name) if *name==sig.params[target].name)
        && scalar(at, sig)
        && at.to_source() == index.to_source()
        && scalar(rhs, sig))
    .then_some((op, wrapping, rhs))
}

fn write<'a>(stmt: &'a Stmt, sig: &FnDecl, captures: usize) -> Option<Write<'a>> {
    let (guard, stmt) = match &stmt.kind {
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } if else_body.is_empty() && then_body.len() == 1 && simple_guard(cond, sig) => {
            (Some(cond), &then_body[0])
        }
        _ => (None, stmt),
    };
    let (name, index, value) = match &stmt.kind {
        StmtKind::Assign { name, value } => (name, None, value),
        StmtKind::IndexAssign {
            array,
            index,
            fields,
            value,
        } if fields.is_empty() && scalar(index, sig) => (array, Some(index), value),
        _ => return None,
    };
    let target = sig.params[..captures]
        .iter()
        .position(|p| p.name == *name)?;
    match (&sig.params[target].ty, index) {
        (Type::I64, None) if scalar(value, sig) => {}
        (Type::Array(t, _), Some(i))
            if **t == Type::I64
                && (scalar(value, sig) || cell_update(value, i, sig, target).is_some()) => {}
        _ => return None,
    }
    Some(Write {
        target,
        guard,
        index,
        value,
    })
}

pub(super) fn capture_update(sig: &FnDecl) -> Option<Update<'_>> {
    if !is_closure_body_name(&sig.name)
        || sig.mono_origin.as_ref() != Some(&sig.name)
        || !sig.effects.is_empty()
    {
        return None;
    }
    let captures = sig
        .params
        .iter()
        .take_while(|p| p.ownership == Ownership::Inout)
        .count();
    if !(1..=4).contains(&captures)
        || sig.params[..captures]
            .iter()
            .enumerate()
            .any(|(i, p)| p.name != format!("__capture_{i}"))
        || sig.params[captures..]
            .iter()
            .any(|p| p.ownership != Ownership::Copy || p.ty != Type::I64)
    {
        return None;
    }
    let (body, returned) = match sig.body.split_last()? {
        (
            Stmt {
                kind: StmtKind::Return(e),
                ..
            },
            body,
        ) => {
            let result = match &e.kind {
                ExprKind::Var(name) if sig.ret_ty == Type::I64 => CaptureReturn::Target(
                    sig.params[..captures]
                        .iter()
                        .position(|p| p.name == *name && p.ty == Type::I64)?,
                ),
                ExprKind::Unit => CaptureReturn::Unit,
                ExprKind::Bool(b) if sig.ret_ty == Type::Bool => {
                    CaptureReturn::Constant(i128::from(*b))
                }
                _ if sig.ret_ty.is_integer() => CaptureReturn::Constant(e.pattern_integer()?),
                _ => return None,
            };
            (body, result)
        }
        _ => (sig.body.as_slice(), CaptureReturn::Unit),
    };
    let writes = body
        .iter()
        .map(|s| write(s, sig, captures))
        .collect::<Option<Vec<_>>>()?;
    (0..captures)
        .all(|i| writes.iter().any(|w| w.target == i))
        .then_some(Update {
            captures,
            writes,
            returned,
        })
}

struct Site<'a> {
    sig: &'a FnDecl,
    paths: Vec<&'a str>,
    inputs: &'a [HirExpr],
    update: Update<'a>,
}

impl Site<'_> {
    fn key(&self, name: &str) -> String {
        format!("$capture:{}:{name}", self.sig.name)
    }

    fn snapshot(&self, st: &mut VerifyState) {
        for (path, param) in self.paths.iter().zip(&self.sig.params) {
            let key = self.key(&param.name);
            st.ssa_map.remove(&key);
            let source = if matches!(param.ty, Type::Array(..)) {
                cells(path)
            } else {
                path.to_string()
            };
            if let Some(old) = st.ssa_map.get(&source).cloned() {
                st.bind_ssa(key, old);
            }
        }
    }
}

impl UnitCx<'_, '_> {
    fn capture_site(&self) -> Option<Site<'_>> {
        let node = self.facts.expr?;
        let HirExprKind::Call {
            target: HirCallTarget::Direct(id, _),
            args,
        } = &node.kind
        else {
            return None;
        };
        let entry = self.view.program.defs.get(*id);
        if !is_closure_body_name(&entry.name) {
            return None;
        }
        let mut roots = vec![self.facts.root_expr(&self.facts.path)?];
        if let Some(word_hir::HirStmtKind::LetMatch { arms, .. }) =
            self.facts.stmt(&self.facts.path)
        {
            for arm in arms {
                if let Some(word_hir::HirStmtKind::Expr(value)) = arm.body.last().map(|s| &s.kind) {
                    roots.push(value);
                }
            }
        }
        loop {
            let current = roots.pop()?;
            if std::ptr::eq(current, node) {
                break;
            }
            if let HirExprKind::Call { args, .. } = &current.kind {
                roots.extend(args);
            }
        }
        let sig = self.contracts().function(&entry.crate_name, &entry.name)?;
        if args.len() != sig.params.len() {
            return None;
        }
        let update = capture_update(sig)?;
        let (targets, inputs) = args.split_at(update.captures);
        let mut paths = Vec::new();
        for target in targets {
            let HirExprKind::Var {
                name,
                res: HirVarRef::Local(_),
            } = &target.kind
            else {
                return None;
            };
            if paths.contains(&name.as_str()) {
                return None;
            }
            paths.push(name.as_str());
        }
        Some(Site {
            sig,
            paths,
            inputs,
            update,
        })
    }

    pub(crate) fn snapshot_nullary_capture(&self, st: &mut VerifyState) {
        if let Some(site) = self.capture_site().filter(|site| site.inputs.is_empty()) {
            site.snapshot(st);
        }
    }

    pub(crate) fn stage_capture_update(&self, st: &mut VerifyState, arg: &Expr, info: &ExprInfo) {
        let Some(site) = self.capture_site() else {
            return;
        };
        let mut actuals = site
            .inputs
            .iter()
            .zip(&site.sig.params[site.paths.len()..])
            .filter(|(node, _)| node.span == arg.span);
        let Some((_, param)) = actuals.next() else {
            return;
        };
        let key = site.key(&param.name);
        st.ssa_map.remove(&key);
        if actuals.next().is_some() {
            return;
        }
        site.snapshot(st);
        if let Some(value) = &info.lin {
            let input = st.fresh(&key);
            st.equate(&input, value.clone());
            st.bind_ssa(key, input);
        }
    }

    pub(crate) fn commit_capture_update(&self, st: &mut VerifyState, path: &str, span: &Span) {
        let Some(site) = self.capture_site() else {
            return;
        };
        if site.paths[0] != path || self.facts.expr.is_none_or(|expr| expr.span != *span) {
            return;
        }
        let staged = site
            .sig
            .params
            .iter()
            .map(|p| st.ssa_map.remove(&site.key(&p.name)))
            .collect::<Vec<_>>();
        let Some(old) = staged.into_iter().collect::<Option<Vec<_>>>() else {
            return;
        };
        let mut subst = site
            .sig
            .params
            .iter()
            .zip(&old)
            .map(|(p, v)| (p.name.clone(), LinExpr::var(v)))
            .collect::<HashMap<_, _>>();
        let mut arrays = old[..site.paths.len()].to_vec();
        let mut view = st.clone();
        view.var_types = site
            .sig
            .params
            .iter()
            .map(|p| (p.name.clone(), p.ty.clone()))
            .collect::<HashMap<_, _>>()
            .into();
        view.ssa_map = Default::default();
        for write in &site.update.writes {
            if let Some(guard) = write.guard {
                let Some(condition) = self.contract_formula_in(guard, st, &mut view, &subst) else {
                    return;
                };
                if self.prove_internal(&st.path_conds, &condition).is_err() {
                    if self
                        .prove_internal(&st.path_conds, &Formula::negation(condition))
                        .is_ok()
                    {
                        continue;
                    }
                    return;
                }
            }
            let i = write.target;
            let param = &site.sig.params[i];
            if let (Some(index), Type::Array(_, len)) = (write.index, &param.ty) {
                let Some(at) = self.contract_measure(index, st, &mut view, &subst) else {
                    return;
                };
                let bounds = Formula::And(vec![
                    Formula::ge(at.clone(), LinExpr::constant(0)),
                    Formula::lt(at.clone(), LinExpr::constant(*len as i128)),
                ]);
                if self.prove_internal(&st.path_conds, &bounds).is_err() {
                    return;
                }
                let at = crate::numeric::pinned(st, at);
                let value = if let Some((op, wrapping, rhs)) =
                    cell_update(write.value, index, site.sig, i)
                {
                    if let ExprKind::Call { callee, .. } = &write.value.kind {
                        if self.view.sig_named(&site.sig.crate_name, callee).is_some() {
                            return;
                        }
                    }
                    let Some(right) = self.contract_measure(rhs, st, &mut view, &subst) else {
                        return;
                    };
                    let left = self.capture_cell(&arrays[i], &at);
                    if wrapping {
                        self.wrapping_value(st, op, &Type::I64, &left, &right)
                    } else {
                        match op {
                            BinOp::Add => left.checked_add(&right),
                            BinOp::Sub => left.checked_sub(&right),
                            BinOp::Mul => crate::numeric::fixed_int(st, &right)
                                .and_then(|k| left.checked_scale(k)),
                            _ => None,
                        }
                    }
                } else {
                    self.contract_measure(write.value, st, &mut view, &subst)
                };
                let Some(value) = value.filter(|v| self.in_type_range(st, v, &Type::I64)) else {
                    return;
                };
                arrays[i] = self.store(&arrays[i], at, value);
            } else {
                let Some(value) = self.contract_measure(write.value, st, &mut view, &subst) else {
                    return;
                };
                if !self.in_type_range(st, &value, &Type::I64) {
                    return;
                }
                subst.insert(param.name.clone(), value);
            }
        }
        for (i, (&path, param)) in site.paths.iter().zip(&site.sig.params).enumerate() {
            if let Type::Array(_, len) = &param.ty {
                let next = &arrays[i];
                st.bind_ssa(cells(path), next.clone());
                if *len <= MAX_PER_KEY_LEN && st.tracked(path).is_some() {
                    for j in 0..*len {
                        if let Some(name) = st.ssa_map.get(&element_key(path, j)).cloned() {
                            st.equate(
                                &name,
                                self.capture_cell(next, &LinExpr::constant(j as i128)),
                            );
                        }
                    }
                }
            } else if let Some(after) = st.ssa_map.get(path).filter(|v| **v != old[i]).cloned() {
                st.equate(&after, subst[&param.name].clone());
            }
        }
    }

    fn capture_cell(&self, old: &str, at: &LinExpr) -> LinExpr {
        let mut version = old.to_owned();
        for _ in 0..MAX_PER_KEY_LEN {
            let theory = self.theory.borrow();
            if let Some((previous, index, value)) = theory.last_store(&version) {
                if index == *at {
                    return value;
                }
                if index.as_const().is_none() || at.as_const().is_none() {
                    break;
                }
                version = previous;
            } else {
                if let Some(value) = at.as_const().and_then(|i| {
                    theory
                        .vector_values(&version)?
                        .get(usize::try_from(i).ok()?)
                }) {
                    return value.clone();
                }
                break;
            }
        }
        self.select(&version, at.clone())
    }

    pub(crate) fn bind_capture_return(&self, st: &mut VerifyState, expr: &Expr, info: &ExprInfo) {
        let Some(site) = self.capture_site() else {
            return;
        };
        if self.facts.expr.is_none_or(|node| node.span != expr.span) {
            return;
        }
        let value = match site.update.returned {
            CaptureReturn::Unit => return,
            CaptureReturn::Target(i) => LinExpr::var(st.current_ssa(site.paths[i])),
            CaptureReturn::Constant(n) => LinExpr::constant(n),
        };
        if let Some(result) = &info.lin {
            st.path_conds.push(Formula::eq(result.clone(), value));
        }
    }
}
