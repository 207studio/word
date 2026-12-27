use crate::UnitCx;
use std::collections::HashMap;
use word_ast::{FnDecl, Ownership};
use word_hir::{
    HirCallTarget, HirExpr, HirExprKind, HirFn, HirStmtKind, HirTy, HirVarRef, IntrinsicKind,
    LocalId,
};

#[derive(Clone, PartialEq, Eq)]
enum Edge {
    Payload,
    Field(String),
    Element,
}

type Origin = Vec<Edge>;
type Origins = HashMap<LocalId, Origin>;

fn disjoint(a: &Origin, b: &Origin) -> bool {
    matches!(
        a.iter().zip(b).find(|(l, r)| l != r),
        Some((Edge::Field(_), Edge::Field(_)))
    )
}

fn measure(f: &HirFn) -> Option<usize> {
    let HirExprKind::Var {
        res: HirVarRef::Local(id),
        ..
    } = f.decreases.as_ref()?.kind
    else {
        return None;
    };
    f.params
        .iter()
        .position(|p| p.local == id && matches!(p.ty, HirTy::Enum(..) | HirTy::Struct(..)))
}

impl UnitCx<'_, '_> {
    pub(crate) fn structural_measure(&self, f: &FnDecl) -> bool {
        self.view
            .program
            .fn_by_name(&f.crate_name, &f.name)
            .and_then(measure)
            .is_some()
    }

    pub(crate) fn structural_call(&self, caller: &FnDecl, callee: &FnDecl) -> bool {
        self.descendant(caller, callee)
            .is_some_and(|origin| !origin.is_empty())
    }

    fn descendant(&self, caller: &FnDecl, callee: &FnDecl) -> Option<Origin> {
        let here = self.facts.expr?;
        let HirExprKind::Call {
            target: HirCallTarget::Direct(id, _),
            args,
        } = &here.kind
        else {
            return None;
        };
        let typed = self.view.program.fn_by_def(*id)?;
        if typed.name != callee.name || typed.crate_name != callee.crate_name {
            return None;
        }
        let actual = args.get(measure(typed)?)?;
        let caller = self
            .view
            .program
            .fn_by_name(&caller.crate_name, &caller.name)?;
        let measured = caller.params.get(measure(caller)?)?;
        let root = measured.local;
        let mut separate: Vec<_> = caller
            .params
            .iter()
            .filter(|p| measured.ownership == Ownership::View && p.ownership == Ownership::Inout)
            .map(|p| p.local)
            .collect();
        let mut origins = Origins::from([(root, Origin::new())]);
        let mut writes = Vec::new();
        let mut parent = word_own::HirPath::default();
        let mut steps = self.facts.path.ordinals().iter().copied();
        loop {
            let index = steps.next()? as usize;
            for i in 0..index {
                let stmt = self.facts.stmt(&parent.child(i))?;
                if !self.stable_stmt(stmt, &separate) {
                    let HirStmtKind::Expr(call) = stmt else {
                        return None;
                    };
                    let HirExprKind::Call {
                        target: HirCallTarget::Direct(previous, _),
                        args,
                    } = &call.kind
                    else {
                        return None;
                    };
                    let [arg] = args.as_slice() else { return None };
                    if *previous != caller.def_id
                        || measured.ownership != Ownership::Inout
                        || !self.stable_expr(arg, None, &separate)
                    {
                        return None;
                    }
                    writes.push(self.origin(arg, &origins)?);
                }
                if let HirStmtKind::Let {
                    local,
                    value,
                    ownership,
                    ..
                } = stmt
                {
                    if let Some(origin) = self.origin(value, &origins) {
                        origins.insert(*local, origin);
                    } else if measured.ownership == Ownership::View
                        && matches!(ownership, Ownership::Copy | Ownership::Own)
                        && self.owned_result(value)
                    {
                        separate.push(*local);
                    }
                }
            }
            let path = parent.child(index);
            let expr = self.facts.root_expr(&path)?;
            let Some(branch) = steps.next() else {
                if matches!(
                    self.facts.stmt(&path)?,
                    HirStmtKind::While { .. }
                        | HirStmtKind::PlaceAssign { .. }
                        | HirStmtKind::ElemStore { .. }
                ) || !self.stable_expr(expr, Some(here), &separate)
                {
                    return None;
                }
                let origin = self.origin(actual, &origins)?;
                return writes
                    .iter()
                    .all(|write| disjoint(write, &origin))
                    .then_some(origin);
            };
            if !self.stable_expr(expr, None, &separate) {
                return None;
            }
            match self.facts.stmt(&path)? {
                HirStmtKind::If { .. } => {}
                HirStmtKind::Match { arms, .. } | HirStmtKind::LetMatch { arms, .. } => {
                    let arm = arms.get(branch as usize)?;
                    if let Some((_, local, _)) = &arm.binding {
                        if matches!(expr.ty, HirTy::Enum(..)) {
                            if let Some(mut path) = self.origin(expr, &origins) {
                                path.push(Edge::Payload);
                                origins.insert(*local, path);
                            }
                        }
                    }
                }
                _ => return None,
            }
            parent = path.child(branch as usize);
        }
    }

    fn origin(&self, expr: &HirExpr, origins: &Origins) -> Option<Origin> {
        match &expr.kind {
            HirExprKind::Var {
                res: HirVarRef::Local(local),
                ..
            } => origins.get(local).cloned(),
            HirExprKind::FieldAccess(base, field) => {
                let mut path = self.origin(base, origins)?;
                let HirTy::Struct(id, _) = &base.ty else {
                    return None;
                };
                let owner = self.view.program.struct_by_def(*id)?;
                (!owner.view_fields.contains(field)
                    && owner
                        .fields
                        .iter()
                        .any(|(n, ty)| n == field && ty == &expr.ty))
                .then_some(())?;
                path.push(Edge::Field(field.clone()));
                Some(path)
            }
            HirExprKind::Call {
                target: HirCallTarget::Direct(id, _),
                args,
            } => {
                let [base] = args.as_slice() else { return None };
                let mut path = self.origin(base, origins)?;
                let getter = self.view.program.fn_by_def(*id)?;
                if !self.owned_projection(getter)
                    || getter.ret_ty != expr.ty
                    || getter.params.first()?.ty != base.ty
                {
                    return None;
                }
                path.push(Edge::Element);
                Some(path)
            }
            _ => None,
        }
    }

    fn stable_stmt(&self, stmt: &HirStmtKind, separate: &[LocalId]) -> bool {
        match stmt {
            HirStmtKind::Let { value, .. }
            | HirStmtKind::Expr(value)
            | HirStmtKind::GhostLet { value, .. } => self.stable_expr(value, None, separate),
            HirStmtKind::Assign { value, .. } if value.ty.is_scalar() => {
                self.stable_expr(value, None, separate)
            }
            HirStmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.stable_expr(cond, None, separate)
                    && [then_body, else_body].iter().all(|body| {
                        matches!(body.last().map(|s| &s.kind), Some(HirStmtKind::Return(_)))
                            || body.iter().all(|s| self.stable_stmt(&s.kind, separate))
                    })
            }
            _ => false,
        }
    }

    fn stable_expr(&self, expr: &HirExpr, current: Option<&HirExpr>, separate: &[LocalId]) -> bool {
        let mut found = current.is_none();
        let mut pending = vec![expr];
        while let Some(node) = pending.pop() {
            match &node.kind {
                HirExprKind::Call { target, .. } | HirExprKind::MethodCall { target, .. } => {
                    if current.is_some_and(|e| std::ptr::eq(node, e)) {
                        found = true;
                    } else if !self.preserves_structure(node, target, separate) {
                        return false;
                    }
                }
                HirExprKind::Closure { .. }
                | HirExprKind::Match { .. }
                | HirExprKind::If { .. }
                | HirExprKind::Opaque
                | HirExprKind::StructLit { .. } => return false,
                _ => {}
            }
            pending.extend((0..).map_while(|i| crate::hir_view::child(Some(node), i)));
        }
        found
    }

    fn owned_result(&self, expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Call { target, .. } | HirExprKind::MethodCall { target, .. } => {
                let HirCallTarget::Direct(id, _) = target else {
                    return false;
                };
                self.view
                    .program
                    .fn_by_def(*id)
                    .is_some_and(|f| matches!(f.ret_ownership, Ownership::Copy | Ownership::Own))
            }
            _ => false,
        }
    }

    fn preserves_structure(
        &self,
        call: &HirExpr,
        target: &HirCallTarget,
        separate: &[LocalId],
    ) -> bool {
        match target {
            HirCallTarget::Direct(id, _) => self.view.program.fn_by_def(*id).is_some_and(|f| {
                let summary = self.view.program.summaries.get_for_callee(&f.crate_name, &f.name);
                f.params.iter().enumerate().all(|(i, p)| match p.ownership {
                    Ownership::View => summary.is_some_and(|s| !s.mutates_params.contains(&i)
                        && !s.frees_params.contains(&i) && !s.replaces_params.contains(&i)),
                    Ownership::Copy => p.ty.is_scalar(),
                    Ownership::Own if p.ty.is_scalar() => true,
                    Ownership::Own | Ownership::Inout => crate::hir_view::child(Some(call), i)
                        .is_some_and(|actual| {
                            matches!(
                                &actual.kind,
                                HirExprKind::Var { res: HirVarRef::Local(id), .. } if separate.contains(id)
                            ) || p.ownership == Ownership::Own && self.owned_result(actual)
                        }),
                }) || self.owned_projection(f)
            }),
            HirCallTarget::Intrinsic(
                IntrinsicKind::Wrapping
                | IntrinsicKind::Min
                | IntrinsicKind::Max
                | IntrinsicKind::SatSub,
                ..,
            ) => true,
            _ => false,
        }
    }
}
