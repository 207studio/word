use crate::array_ssa::{element_key, MAX_PER_KEY_LEN};
use crate::quantified::cells;
use crate::state::{ExprInfo, VerifyState};
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::*;
use word_hir::{HirCallTarget, HirExpr, HirExprKind, HirVarRef};
use word_smt::{Formula, LinExpr};

pub(in crate::closures) struct Update<'a> {
    pub(in crate::closures) index: Option<&'a Expr>,
    pub(in crate::closures) value: &'a Expr,
    pub(in crate::closures) returned: bool,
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
    let returned = match tail {
        [] => false,
        [Stmt {
            kind: StmtKind::Return(e),
            ..
        }] => match &e.kind {
            ExprKind::Var(name) if name == &target.name && sig.ret_ty == Type::I64 => true,
            ExprKind::Unit | ExprKind::Bool(_) | ExprKind::Int(_) => false,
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
    scalar(value, sig).then_some(Update {
        index,
        value,
        returned,
    })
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
        if !is_closure_body_name(&entry.name)
            || !std::ptr::eq(node, self.facts.root_expr(&self.facts.path)?)
        {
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
        let Some(value) = self.contract_measure(site.update.value, st, &mut view, &subst) else {
            return;
        };
        if !self.in_type_range(st, &value, &Type::I64) {
            return;
        }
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
            let next = self.store(&old, crate::numeric::pinned(st, at), value);
            st.bind_ssa(cells(path), next.clone());
            if *len <= MAX_PER_KEY_LEN && st.tracked(path).is_some() {
                for i in 0..*len {
                    if let Some(name) = st.ssa_map.get(&element_key(path, i)).cloned() {
                        st.equate(&name, self.select(&next, LinExpr::constant(i as i128)));
                    }
                }
            }
        } else if let Some(after) = st.ssa_map.get(path).filter(|v| **v != old).cloned() {
            st.equate(&after, value);
        }
    }

    pub(crate) fn bind_capture_return(&self, st: &mut VerifyState, expr: &Expr, info: &ExprInfo) {
        let Some(site) = self.capture_site() else {
            return;
        };
        if site.update.returned && self.facts.expr.is_some_and(|node| node.span == expr.span) {
            if let Some(result) = &info.lin {
                st.path_conds.push(Formula::eq(
                    result.clone(),
                    LinExpr::var(st.current_ssa(site.path)),
                ));
            }
        }
    }
}
