use crate::cap::fn_canonical_key;
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::{ExprKind, FnDecl, Ownership, Type};
use word_hir::{
    HirCallTarget, HirExpr, HirExprKind, HirFn, HirStmtKind, HirTy, HirVarRef, IntrinsicKind,
    LocalId,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Root,
    Child,
}

type Origins = HashMap<LocalId, Origin>;

fn measure(f: &FnDecl) -> Option<usize> {
    let ExprKind::Var(name) = &f.decreases.as_ref()?.kind else {
        return None;
    };
    f.params.iter().position(|p| {
        p.name == *name && matches!(p.ty, Type::Enum(_) | Type::Struct(_) | Type::Generic { .. })
    })
}

impl UnitCx<'_, '_> {
    pub(crate) fn structural_measure(&self, f: &FnDecl) -> bool {
        measure(f).is_some()
    }

    pub(crate) fn structural_call(&self, caller: &FnDecl, callee: &FnDecl) -> bool {
        self.descendant(caller, callee) == Some(Origin::Child)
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
        let actual = args.get(measure(callee)?)?;
        let measured = caller.params.get(measure(caller)?)?;
        let root = self.facts.params.get(&measured.name)?;
        let mut separate: Vec<_> = caller
            .params
            .iter()
            .filter(|p| measured.ownership == Ownership::View && p.ownership == Ownership::Inout)
            .filter_map(|p| self.facts.params.get(&p.name).copied())
            .collect();
        let mut origins = Origins::from([(*root, Origin::Root)]);
        let mut parent = word_own::HirPath::default();
        let mut steps = self.facts.path.ordinals().iter().copied();
        loop {
            let index = steps.next()? as usize;
            for i in 0..index {
                let stmt = self.facts.stmt(&parent.child(i))?;
                if !self.stable_stmt(stmt, &separate) {
                    return None;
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
                return self.origin(actual, &origins);
            };
            if !self.stable_expr(expr, None, &separate) {
                return None;
            }
            match self.facts.stmt(&path)? {
                HirStmtKind::If { .. } => {}
                HirStmtKind::Match { arms, .. } | HirStmtKind::LetMatch { arms, .. } => {
                    let arm = arms.get(branch as usize)?;
                    if let Some((_, local, _)) = &arm.binding {
                        if matches!(expr.ty, HirTy::Enum(..))
                            && self.origin(expr, &origins).is_some()
                        {
                            origins.insert(*local, Origin::Child);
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
            } => origins.get(local).copied(),
            HirExprKind::FieldAccess(base, field) => {
                self.origin(base, origins)?;
                let HirTy::Struct(id, _) = &base.ty else {
                    return None;
                };
                let owner = self.view.program.struct_by_def(*id)?;
                (!owner.view_fields.contains(field)
                    && owner
                        .fields
                        .iter()
                        .any(|(n, ty)| n == field && ty == &expr.ty))
                .then_some(Origin::Child)
            }
            HirExprKind::Call {
                target: HirCallTarget::Direct(id, _),
                args,
            } => {
                let [base] = args.as_slice() else { return None };
                self.origin(base, origins)?;
                let getter = self.view.program.fn_by_def(*id)?;
                self.box_projection(getter).then_some(Origin::Child)
            }
            _ => None,
        }
    }

    fn box_projection(&self, getter: &HirFn) -> bool {
        let ([param], [stmt]) = (getter.params.as_slice(), getter.body.as_slice()) else {
            return false;
        };
        if getter.crate_name != "std-alloc"
            || !matches!(param.ownership, Ownership::View | Ownership::Inout)
            || getter.ret_ownership != param.ownership
        {
            return false;
        }
        let HirStmtKind::Return(value) = &stmt.kind else {
            return false;
        };
        let HirExprKind::Call {
            target: HirCallTarget::Intrinsic(IntrinsicKind::MemPlace, _, types),
            args,
        } = &value.kind
        else {
            return false;
        };
        let ([ptr, offset], [element]) = (args.as_slice(), types.as_slice()) else {
            return false;
        };
        let HirExprKind::FieldAccess(b, field) = &ptr.kind else {
            return false;
        };
        if !matches!(&b.kind, HirExprKind::Var { res: HirVarRef::Local(id), .. } if *id == param.local)
            || field != "ptr"
            || !matches!(offset.kind, HirExprKind::Int(0))
            || element != &getter.ret_ty
        {
            return false;
        }
        let HirTy::Struct(box_id, _) = &param.ty else {
            return false;
        };
        let Some(owner) = self.view.program.struct_by_def(*box_id) else {
            return false;
        };
        if owner.crate_name != "std-alloc"
            || !matches!(owner.fields.as_slice(), [(field, HirTy::I64)] if field == "ptr")
        {
            return false;
        }
        let Some(unit) = self
            .items
            .units
            .iter()
            .find(|u| u.type_name == owner.name && u.function.crate_name == owner.crate_name)
        else {
            return false;
        };
        let key = fn_canonical_key(&unit.function);
        let target = match element {
            HirTy::Struct(id, _) | HirTy::Enum(id, _) => self.view.program.defs.get(*id),
            _ => return false,
        };
        let target_key = self.types.type_key(&target.crate_name, &target.name);
        self.has_structural_drop(&unit.function, &key)
            && self
                .call_graph
                .implicit_drops
                .get(&key)
                .is_some_and(|targets| targets.len() == 1 && targets.contains(&target_key))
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
                f.params.iter().enumerate().all(|(i, p)| match p.ownership {
                    Ownership::View => true,
                    Ownership::Copy => p.ty.is_scalar(),
                    Ownership::Own if p.ty.is_scalar() => true,
                    Ownership::Own | Ownership::Inout => crate::hir_view::child(Some(call), i)
                        .is_some_and(|actual| {
                            matches!(
                                &actual.kind,
                                HirExprKind::Var { res: HirVarRef::Local(id), .. } if separate.contains(id)
                            ) || p.ownership == Ownership::Own && self.owned_result(actual)
                        }),
                }) || self.box_projection(f)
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
