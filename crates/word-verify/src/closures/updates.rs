use crate::array_ssa::{element_key, MAX_PER_KEY_LEN};
use crate::quantified::cells;
use crate::state::{ExprInfo, VerifyState};
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::*;
use word_hir::{HirCallTarget, HirExpr, HirExprKind, HirVarRef};
use word_smt::{Formula, LinExpr};

#[derive(Debug)]
pub(super) enum CaptureReturn {
    Unit,
    Target,
    Constant(i128),
}

pub(in crate::closures) struct Update<'a> {
    pub(in crate::closures) guard: Option<&'a Expr>,
    pub(in crate::closures) index: Option<&'a Expr>,
    pub(in crate::closures) value: &'a Expr,
    pub(in crate::closures) returned: CaptureReturn,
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

fn cell_update<'a>(value: &'a Expr, index: &Expr, sig: &FnDecl) -> Option<(BinOp, bool, &'a Expr)> {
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
    (matches!(&base.kind,ExprKind::Var(name) if *name==sig.params[0].name)
        && scalar(at, sig)
        && at.to_source() == index.to_source()
        && scalar(rhs, sig))
    .then_some((op, wrapping, rhs))
}

pub(in crate::closures) fn capture_update(sig: &FnDecl) -> Option<Update<'_>> {
    if !is_closure_body_name(&sig.name)
        || sig.mono_origin.as_ref() != Some(&sig.name)
        || !sig.effects.is_empty()
    {
        return None;
    }
    let (target, params) = sig.params.split_first()?;
    if target.ownership != Ownership::Inout
        || target.name != "__capture_0"
        || params.is_empty()
        || params
            .iter()
            .any(|p| p.ownership != Ownership::Copy || p.ty != Type::I64)
    {
        return None;
    }
    let (first, tail) = sig.body.split_first()?;
    let (guard, first) = match &first.kind {
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } if else_body.is_empty() && then_body.len() == 1 && simple_guard(cond, sig) => {
            (Some(cond), &then_body[0])
        }
        _ => (None, first),
    };
    let returned = match tail {
        [] => CaptureReturn::Unit,
        [Stmt {
            kind: StmtKind::Return(e),
            ..
        }] => match &e.kind {
            ExprKind::Var(name) if name == &target.name && sig.ret_ty == Type::I64 => {
                CaptureReturn::Target
            }
            ExprKind::Unit => CaptureReturn::Unit,
            ExprKind::Bool(b) if sig.ret_ty == Type::Bool => {
                CaptureReturn::Constant(i128::from(*b))
            }
            ExprKind::Int(n) if sig.ret_ty.is_integer() => CaptureReturn::Constant(i128::from(*n)),
            _ => return None,
        },
        _ => return None,
    };
    let (index, value) = match &first.kind {
        StmtKind::Assign { name, value } if *name == target.name && target.ty == Type::I64 => {
            (None, value)
        }
        StmtKind::IndexAssign {
            array,
            index,
            fields,
            value,
        } if *array == target.name
            && fields.is_empty()
            && matches!(&target.ty,Type::Array(t,_) if **t==Type::I64)
            && scalar(index, sig) =>
        {
            (Some(index), value)
        }
        _ => return None,
    };
    (scalar(value, sig) || index.and_then(|i| cell_update(value, i, sig)).is_some()).then_some(
        Update {
            guard,
            index,
            value,
            returned,
        },
    )
}

struct Site<'a> {
    sig: &'a FnDecl,
    path: &'a str,
    inputs: &'a [HirExpr],
    update: Update<'a>,
}

impl Site<'_> {
    fn key(&self, name: &str) -> String {
        format!("$capture:{}:{name}", self.sig.name)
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
        let root = self.facts.root_expr(&self.facts.path)?;
        let arm_result = matches!(self.facts.stmt(&self.facts.path),
            Some(word_hir::HirStmtKind::LetMatch{arms,..}) if arms.iter().any(|arm|
                matches!(arm.body.last().map(|s|&s.kind), Some(word_hir::HirStmtKind::Expr(value)) if std::ptr::eq(node,value))));
        if !is_closure_body_name(&entry.name) || !(std::ptr::eq(node, root) || arm_result) {
            return None;
        }
        let sig = self.contracts().function(&entry.crate_name, &entry.name)?;
        let update = capture_update(sig)?;
        let (target, inputs) = args.split_first()?;
        let HirExprKind::Var {
            name: path,
            res: HirVarRef::Local(_),
        } = &target.kind
        else {
            return None;
        };
        if args.len() != sig.params.len() {
            return None;
        }
        Some(Site {
            sig,
            path,
            inputs,
            update,
        })
    }

    pub(crate) fn stage_capture_update(&self, st: &mut VerifyState, arg: &Expr, info: &ExprInfo) {
        let Some(site) = self.capture_site() else {
            return;
        };
        let mut actuals = site
            .inputs
            .iter()
            .zip(&site.sig.params[1..])
            .filter(|(node, _)| node.span == arg.span);
        let Some((_, param)) = actuals.next() else {
            return;
        };
        if actuals.next().is_some() {
            return;
        }
        let key = site.key(&param.name);
        st.ssa_map.remove(&key);
        let Some(value) = &info.lin else {
            return;
        };
        let input = st.fresh(&key);
        st.equate(&input, value.clone());
        st.bind_ssa(key, input);
        let before = if site.update.index.is_some() {
            cells(site.path)
        } else {
            site.path.to_owned()
        };
        if let Some(old) = st.ssa_map.get(&before).cloned() {
            st.bind_ssa(site.key(""), old);
        }
    }

    pub(crate) fn commit_capture_update(&self, st: &mut VerifyState, path: &str, span: &Span) {
        let Some(site) = self.capture_site() else {
            return;
        };
        if site.path != path || self.facts.expr.is_none_or(|expr| expr.span != *span) {
            return;
        }
        let mut subst = HashMap::new();
        let old = st.ssa_map.remove(&site.key(""));
        for param in &site.sig.params[1..] {
            if let Some(input) = st.ssa_map.remove(&site.key(&param.name)) {
                subst.insert(param.name.clone(), LinExpr::var(input));
            }
        }
        let Some(old) = old.filter(|_| subst.len() == site.inputs.len()) else {
            return;
        };
        let target = &site.sig.params[0];
        subst.insert(target.name.clone(), LinExpr::var(&old));
        let mut view = st.clone();
        view.var_types = site
            .sig
            .params
            .iter()
            .map(|p| (p.name.clone(), p.ty.clone()))
            .collect::<HashMap<_, _>>()
            .into();
        view.ssa_map = Default::default();
        let execute = if let Some(guard) = site.update.guard {
            let Some(condition) = self.contract_formula_in(guard, st, &mut view, &subst) else {
                return;
            };
            if self.prove_internal(&st.path_conds, &condition).is_ok() {
                true
            } else if self
                .prove_internal(&st.path_conds, &Formula::negation(condition))
                .is_ok()
            {
                false
            } else {
                return;
            }
        } else {
            true
        };
        if let (Some(index), Type::Array(_, len)) = (site.update.index, &target.ty) {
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
            let next = if execute {
                let value = if let Some((op, wrapping, rhs)) =
                    cell_update(site.update.value, index, site.sig)
                {
                    if let ExprKind::Call { callee, .. } = &site.update.value.kind {
                        if self.view.sig_named(&site.sig.crate_name, callee).is_some() {
                            return;
                        }
                    }
                    let Some(right) = self.contract_measure(rhs, st, &mut view, &subst) else {
                        return;
                    };
                    let left = self.capture_cell(&old, &at);
                    let Some(result) = (if wrapping {
                        self.wrapping_value(st, op, &Type::I64, &left, &right)
                    } else {
                        match op {
                            BinOp::Add => left.checked_add(&right),
                            BinOp::Sub => left.checked_sub(&right),
                            BinOp::Mul => crate::numeric::fixed_int(st, &right)
                                .and_then(|k| left.checked_scale(k)),
                            _ => None,
                        }
                    }) else {
                        return;
                    };
                    result
                } else {
                    let Some(value) =
                        self.contract_measure(site.update.value, st, &mut view, &subst)
                    else {
                        return;
                    };
                    value
                };
                if !self.in_type_range(st, &value, &Type::I64) {
                    return;
                }
                self.store(&old, at, value)
            } else {
                old
            };
            st.bind_ssa(cells(path), next.clone());
            if *len <= MAX_PER_KEY_LEN && st.tracked(path).is_some() {
                for i in 0..*len {
                    if let Some(name) = st.ssa_map.get(&element_key(path, i)).cloned() {
                        st.equate(
                            &name,
                            self.capture_cell(&next, &LinExpr::constant(i as i128)),
                        );
                    }
                }
            }
        } else if let Some(after) = st.ssa_map.get(path).filter(|v| **v != old).cloned() {
            let value = if execute {
                let Some(value) = self.contract_measure(site.update.value, st, &mut view, &subst)
                else {
                    return;
                };
                if !self.in_type_range(st, &value, &Type::I64) {
                    return;
                }
                value
            } else {
                LinExpr::var(old)
            };
            st.equate(&after, value);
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
            CaptureReturn::Target => LinExpr::var(st.current_ssa(site.path)),
            CaptureReturn::Constant(n) => LinExpr::constant(n),
        };
        if let Some(result) = &info.lin {
            st.path_conds.push(Formula::eq(result.clone(), value));
        }
    }
}
