use crate::{confirm::Model, facts::Facts};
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

fn eval(e: &Expr, vars: &Model) -> Option<i128> {
    let get = |x| eval(x, vars);
    let value = match &e.kind {
        ExprKind::Var(v) => *vars.get(v)?,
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
}

impl Replay<'_> {
    fn block(&mut self, stmts: &[Stmt]) -> Option<Flow> {
        let mut locals = Vec::new();
        for stmt in stmts {
            self.steps = self.steps.checked_sub(1)?;
            match &stmt.kind {
                StmtKind::Let {
                    name,
                    value,
                    ty: Type::I64 | Type::Bool | Type::Infer,
                    refinement: None,
                    ..
                } if !self.vars.contains_key(name) => {
                    self.vars.insert(name.clone(), eval(value, &self.vars)?);
                    locals.push(name);
                }
                StmtKind::Assign { name, value } => {
                    let n = eval(value, &self.vars)?;
                    *self.vars.get_mut(name)? = n;
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let branch = if eval(cond, &self.vars)? != 0 {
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
                    while eval(cond, &self.vars)? != 0 {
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
                StmtKind::Return(e) => return Some(Flow::Return(stmt.span, eval(e, &self.vars)?)),
                _ => return None,
            }
        }
        for name in locals {
            self.vars.remove(name);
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
    predicate: &Expr,
) -> Option<Model> {
    if !matches!(code, "E_POSTCOND_FAIL" | "E_LOOP_INV_PRESERVE")
        || f.params.iter().any(|p| {
            !matches!(p.ty, Type::I64 | Type::Bool)
                || p.refinement.is_some()
                || p.ownership == Ownership::Inout
        })
    {
        return None;
    }
    inputs(f, facts, model).into_iter().find_map(|entry| {
        if !f.requires.iter().all(|req| eval(req, &entry) == Some(1)) {
            return None;
        }
        let mut run = Replay {
            vars: entry.clone(),
            remaining: 8,
            target: span,
            steps: 512,
        };
        let mut values = match run.block(&f.body)? {
            Flow::Return(at, v) if at == *span && code == "E_POSTCOND_FAIL" => {
                let mut scope = entry.clone();
                scope.insert("ret".into(), v);
                if eval(predicate, &scope)? != 0 {
                    return None;
                }
                run.vars
            }
            Flow::Failed(before) if code == "E_LOOP_INV_PRESERVE" => before,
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
