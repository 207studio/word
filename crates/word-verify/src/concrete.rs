use crate::{confirm::Model, facts::Facts};
use std::collections::BTreeMap;
use word_ast::*;
use word_smt::LinExpr;

pub(crate) fn inputs(f: &FnDecl, facts: &Facts, proposal: &Model) -> Vec<Model> {
    let mut values = vec![Model::new(); 6];
    for param in &f.params {
        let key = &param.name;
        let (lo, hi) = crate::interval::extract_lin_bounds(facts, &LinExpr::var(key))
            .or_else(|| param.ty.int_bounds())
            .unwrap_or((0, 1));
        if lo > hi {
            return Vec::new();
        }
        for (model, n) in values
            .iter_mut()
            .zip([0, 1, 2, *proposal.get(key).unwrap_or(&0), lo, hi])
        {
            model.insert(key.clone(), n.clamp(lo, hi));
        }
    }
    values.dedup();
    values
}

pub(crate) fn eval(e: &Expr, vars: &Model) -> Option<i128> {
    eval_with(e, vars, &|_| false, &mut |_, _, _| None)
}

fn eval_with(
    e: &Expr,
    vars: &Model,
    builtin: &dyn Fn(&str) -> bool,
    read: &mut impl FnMut(&Expr, &str, i128) -> Option<i128>,
) -> Option<i128> {
    let mut get = |x| eval_with(x, vars, builtin, read);
    let value = match &e.kind {
        ExprKind::Var(v) => *vars.get(v)?,
        ExprKind::Index(base, at) => {
            let ExprKind::Var(name) = &base.kind else {
                return None;
            };
            let index = get(at)?;
            read(e, name, index)?
        }
        ExprKind::Call { callee, args, .. } if builtin(callee) => {
            let [a, b] = args.as_slice() else { return None };
            let op = crate::numeric::wrapping_op(callee)?;
            crate::numeric::fixed_width(op, get(a)?, get(b)?, &Type::I64)?
        }
        ExprKind::Int(n) => i128::from(*n),
        ExprKind::Bool(b) => i128::from(*b),
        ExprKind::UnOp(UnOp::Neg, x) => get(x)?.checked_neg()?,
        ExprKind::UnOp(UnOp::Not, x) => i128::from(get(x)? == 0),
        ExprKind::BinOp(op, l, r) => {
            let a = get(l)?;
            match op {
                BinOp::And => i128::from(a != 0 && get(r)? != 0),
                BinOp::Or => i128::from(a != 0 || get(r)? != 0),
                BinOp::Add => a.checked_add(get(r)?)?,
                BinOp::Sub => a.checked_sub(get(r)?)?,
                BinOp::Eq => i128::from(a == get(r)?),
                BinOp::Ne => i128::from(a != get(r)?),
                BinOp::Gt => i128::from(a > get(r)?),
                BinOp::Lt => i128::from(a < get(r)?),
                BinOp::Ge => i128::from(a >= get(r)?),
                BinOp::Le => i128::from(a <= get(r)?),
                _ => crate::confirm::apply(*op, a, get(r)?, &Type::I64)?,
            }
        }
        _ => return None,
    };
    i64::try_from(value).ok().map(i128::from)
}

enum Flow {
    Next,
    Break,
    Return(Span, i128),
    Failed(Model),
}

struct Replay<'a> {
    vars: Model,
    remaining: usize,
    target: &'a Span,
    steps: usize,
    sequences: BTreeMap<String, Vec<i128>>,
    failed_access: Option<Model>,
    has_views: bool,
    builtin: &'a dyn Fn(&str) -> bool,
}

fn index_witness(index: &Expr, value: i128, vars: &Model) -> Model {
    match &index.kind {
        ExprKind::Var(key) => Model::from([(key.clone(), value)]),
        _ => vars.clone(),
    }
}

impl Replay<'_> {
    fn value(&mut self, expr: &Expr) -> Option<i128> {
        eval_with(expr, &self.vars, self.builtin, &mut |at, name, index| {
            let seq = self.sequences.get(name)?;
            let value = usize::try_from(index).ok().and_then(|i| seq.get(i));
            if value.is_none() && at.span == *self.target {
                let ExprKind::Index(_, idx) = &at.kind else {
                    return None;
                };
                self.failed_access = Some(index_witness(idx, index, &self.vars));
            }
            value.copied()
        })
    }

    fn sequence(&self, expr: &Expr) -> Option<Vec<i128>> {
        match &expr.kind {
            ExprKind::ArrayLit(items) if items.len() <= 512 => {
                items.iter().map(|e| eval(e, &self.vars)).collect()
            }
            ExprKind::ArrayRepeat(item, n) if *n <= 512 => Some(vec![eval(item, &self.vars)?; *n]),
            ExprKind::Call { callee, args, .. } if (self.builtin)(callee) => {
                let [base, start, end] = args.as_slice() else {
                    return None;
                };
                let ExprKind::Var(name) = &base.kind else {
                    return None;
                };
                let lo = usize::try_from(eval(start, &self.vars)?).ok()?;
                let bound = usize::try_from(eval(end, &self.vars)?).ok()?;
                let hi = match callee.as_str() {
                    "slice.from_array" => lo.checked_add(bound)?,
                    "slice.sub" | "slice.subslice" => bound,
                    _ => return None,
                };
                Some(self.sequences.get(name)?.get(lo..hi)?.to_vec())
            }
            _ => None,
        }
    }

    fn block(&mut self, stmts: &[Stmt]) -> Option<Flow> {
        let mut locals = Vec::new();
        for stmt in stmts {
            self.steps = self.steps.checked_sub(1)?;
            match &stmt.kind {
                StmtKind::Let {
                    name,
                    value,
                    ty,
                    refinement: None,
                    ..
                } if !self.vars.contains_key(name) && !self.sequences.contains_key(name) => {
                    if let Some(seq) = self.sequence(value) {
                        match ty {
                            Type::Infer => {}
                            Type::Array(elem, _) | Type::Slice(elem) if **elem == Type::I64 => {}
                            _ => return None,
                        }
                        self.has_views |= matches!(value.kind, ExprKind::Call { .. });
                        self.sequences.insert(name.clone(), seq);
                    } else if matches!(ty, Type::I64 | Type::Bool | Type::Infer) {
                        let n = self.value(value)?;
                        self.vars.insert(name.clone(), n);
                    } else {
                        return None;
                    }
                    locals.push(name);
                }
                StmtKind::Expr(e) => {
                    self.value(e)?;
                }
                StmtKind::Assign { name, value } => {
                    let n = self.value(value)?;
                    *self.vars.get_mut(name)? = n;
                }
                StmtKind::IndexAssign {
                    array,
                    index,
                    value,
                    fields,
                } if fields.is_empty() && !self.has_views => {
                    let at = self.value(index)?;
                    let rhs = self.value(value)?;
                    let seq = self.sequences.get_mut(array)?;
                    let Some(slot) = usize::try_from(at).ok().and_then(|i| seq.get_mut(i)) else {
                        if stmt.span == *self.target {
                            self.failed_access = Some(index_witness(index, at, &self.vars));
                        }
                        return None;
                    };
                    *slot = rhs;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let branch = if self.value(cond)? != 0 {
                        then_body
                    } else {
                        else_body
                    };
                    match self.block(branch)? {
                        Flow::Next => {}
                        exit => return Some(exit),
                    }
                }
                StmtKind::Break => return Some(Flow::Break),
                StmtKind::While {
                    test_prefix,
                    cond,
                    body,
                    invariants,
                    ..
                } if test_prefix.is_empty() => {
                    while self.value(cond)? != 0 {
                        self.remaining = self.remaining.checked_sub(1)?;
                        let inv = invariants.iter().find(|inv| inv.span == *self.target);
                        let before = inv.map(|_| self.vars.clone());
                        match self.block(body)? {
                            Flow::Break => break,
                            Flow::Next => {}
                            exit => return Some(exit),
                        }
                        if let Some(inv) = inv {
                            if eval(inv, &self.vars)? == 0 {
                                return Some(Flow::Failed(before?));
                            }
                        }
                    }
                }
                StmtKind::Return(e) => return Some(Flow::Return(stmt.span, self.value(e)?)),
                _ => return None,
            }
        }
        for name in locals {
            self.vars.remove(name);
            self.sequences.remove(name);
        }
        Some(Flow::Next)
    }
}

pub(crate) fn replay(
    f: &FnDecl,
    facts: &Facts,
    model: &Model,
    span: &Span,
    code: &str,
    predicate: Option<&Expr>,
    builtin: &dyn Fn(&str) -> bool,
) -> Option<Model> {
    let bounds = matches!(code, "E_BOUNDS_UNPROVEN" | "E_SLICE_BOUNDS");
    if !bounds && !matches!(code, "E_POSTCOND_FAIL" | "E_LOOP_INV_PRESERVE")
        || f.params.iter().any(|p| {
            p.refinement.is_some()
                || p.ownership == Ownership::Inout
                || !(matches!(p.ty, Type::I64 | Type::Bool)
                    || bounds && matches!(&p.ty, Type::Array(elem, n) if *n <= 512 && (elem.is_integer() || **elem == Type::Bool)))
        })
    {
        return None;
    }
    inputs(f, facts, model).into_iter().find_map(|mut entry| {
        let mut sequences = BTreeMap::new();
        for p in &f.params {
            if let Type::Array(_, n) = p.ty {
                entry.remove(&p.name);
                sequences.insert(p.name.clone(), vec![0; n]);
            }
        }
        if !f.requires.iter().all(|req| eval(req, &entry) == Some(1)) {
            return None;
        }
        let mut run = Replay {
            vars: entry.clone(),
            remaining: if bounds { 16 } else { 8 },
            sequences,
            has_views: false,
            failed_access: None,
            builtin,
            target: span,
            steps: 512,
        };
        let mut values = match run.block(&f.body) {
            None if bounds => {
                let mut witness = run.failed_access?;
                for (key, n) in &entry {
                    witness.entry(key.clone()).or_insert(*n);
                }
                witness
            }
            Some(Flow::Return(at, v)) if at == *span && code == "E_POSTCOND_FAIL" => {
                let mut scope = entry.clone();
                scope.insert("ret".into(), v);
                if eval(predicate?, &scope)? != 0 {
                    return None;
                }
                run.vars
            }
            Some(Flow::Failed(before)) if code == "E_LOOP_INV_PRESERVE" => before,
            _ => return None,
        };
        for (key, n) in entry {
            if values.get(&key) != Some(&n) {
                values.insert(format!("old({key})"), n);
            }
        }
        Some(values)
    })
}
