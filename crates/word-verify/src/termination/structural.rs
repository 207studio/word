use crate::UnitCx;
use std::collections::{HashMap, HashSet};
use word_ast::{FnDecl, Ownership};
use word_hir::{
    DefId, HirCallTarget, HirExpr, HirExprKind, HirFn, HirStmt, HirStmtKind, HirTy, HirVarRef,
    IntrinsicKind, LocalId,
};

#[derive(Clone, PartialEq, Eq)]
enum Edge {
    Payload,
    Field(String),
    Projection(DefId),
    Index,
}

type Origin = Vec<Edge>;
type Origins = HashMap<LocalId, Origin>;

fn disjoint(a: &Origin, b: &Origin) -> bool {
    matches!(
        a.iter().zip(b).find(|(l, r)| l != r),
        Some((Edge::Field(_), Edge::Field(_)))
    )
}

fn scalar_alias(expr: &HirExpr) -> bool {
    expr.ty.is_scalar()
        && matches!(
            expr.kind,
            HirExprKind::Var {
                res: HirVarRef::Local(_),
                ..
            } | HirExprKind::Int(_)
                | HirExprKind::Bool(_)
        )
}

impl UnitCx<'_, '_> {
    fn measure(&self, f: &HirFn) -> Option<usize> {
        if f.decreases.is_none() {
            let key = word_hir::canonical_key(&f.crate_name, &f.name);
            let edges = self.call_graph.edges.get(&key)?;
            if f.is_proof()
                || !edges.contains(&key)
                || edges.iter().any(|other| {
                    other != &key && self.call_graph.in_same_recursive_scc(&key, other)
                })
            {
                return None;
            }
            let mut candidates =
                f.params
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| match (&p.ty, p.ownership) {
                        (HirTy::Enum(..) | HirTy::Struct(..), Ownership::View) => true,
                        (HirTy::Enum(id, _), Ownership::Own | Ownership::Copy) => {
                            self.view.program.enum_by_def(*id).is_some_and(|decl| {
                                decl.variants.iter().any(|v| v.payload.is_some())
                            })
                        }
                        _ => false,
                    });
            let (index, _) = candidates.next()?;
            return candidates.next().is_none().then_some(index);
        }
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

    pub(crate) fn structural_measure(&self, f: &FnDecl) -> bool {
        self.view
            .program
            .fn_by_name(&f.crate_name, &f.name)
            .and_then(|typed| self.measure(typed))
            .is_some()
    }

    pub(crate) fn structural_call(&self, caller: &FnDecl, callee: &FnDecl) -> bool {
        self.facts.expr.is_some_and(|here| {
            self.descendant(caller, callee, here, &self.facts.path)
                .is_some_and(|origin| !origin.is_empty())
        })
    }

    pub(super) fn inferred_descent(&self, f: &FnDecl) -> bool {
        if f.decreases.is_some() || !self.structural_measure(f) {
            return false;
        }
        let Some(typed) = self.view.program.fn_by_name(&f.crate_name, &f.name) else {
            return false;
        };
        let mut found = false;
        let mut blocks = vec![(word_own::HirPath::default(), typed.body.as_slice())];
        while let Some((parent, body)) = blocks.pop() {
            for (index, stmt) in body.iter().enumerate() {
                let path = parent.child(index);
                match &stmt.kind {
                    HirStmtKind::If {
                        then_body: a,
                        else_body: b,
                        ..
                    }
                    | HirStmtKind::While {
                        test_prefix: a,
                        body: b,
                        ..
                    } => {
                        blocks.push((path.child(0), a));
                        blocks.push((path.child(1), b));
                    }
                    HirStmtKind::Match { arms, .. } | HirStmtKind::LetMatch { arms, .. } => {
                        blocks.extend(
                            arms.iter()
                                .enumerate()
                                .map(|(i, arm)| (path.child(i), arm.body.as_slice())),
                        );
                    }
                    _ => {}
                }
                let mut pending = Vec::from_iter(self.facts.root_expr(&path));
                while let Some(node) = pending.pop() {
                    if matches!(node.kind, HirExprKind::Call {target: HirCallTarget::Direct(id, _), ..} if id == typed.def_id)
                    {
                        if self
                            .descendant(f, f, node, &path)
                            .is_none_or(|origin| origin.is_empty())
                        {
                            return false;
                        }
                        found = true;
                    }
                    pending.extend((0..).map_while(|i| crate::hir_view::child(Some(node), i)));
                }
            }
        }
        found
    }

    fn descendant(
        &self,
        caller: &FnDecl,
        callee: &FnDecl,
        here: &HirExpr,
        call_path: &word_own::HirPath,
    ) -> Option<Origin> {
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
        let actual = args.get(self.measure(typed)?)?;
        let caller = self
            .view
            .program
            .fn_by_name(&caller.crate_name, &caller.name)?;
        let measured = caller.params.get(self.measure(caller)?)?;
        let root = measured.local;
        let mut separate: Vec<_> = caller
            .params
            .iter()
            .filter(|p| {
                matches!(measured.ownership, Ownership::View | Ownership::Own)
                    && p.ownership == Ownership::Inout
            })
            .map(|p| p.local)
            .collect();
        let mut origins = Origins::from([(root, Origin::new())]);
        let mut writes = Vec::new();
        let mut parent = word_own::HirPath::default();
        let mut steps = call_path.ordinals().iter().copied();
        loop {
            let index = steps.next()? as usize;
            for i in 0..index {
                let stmt = self.facts.stmt(&parent.child(i))?;
                if !self.stable_stmt(stmt, &separate, false) {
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
                stmt @ HirStmtKind::While { .. } if self.stable_stmt(stmt, &separate, true) => {}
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

    pub(crate) fn owned_projection(&self, getter: &HirFn) -> bool {
        let mut pending = vec![getter];
        let mut checked = HashSet::new();
        while let Some(f) = pending.pop() {
            if !checked.insert(f.def_id) {
                continue;
            }
            let Some((receiver, rest)) = f.params.split_first() else {
                return false;
            };
            let valid_mode = match receiver.ownership {
                Ownership::View | Ownership::Inout => f.ret_ownership == receiver.ownership,
                Ownership::Own => matches!(f.ret_ownership, Ownership::Own | Ownership::Copy),
                Ownership::Copy => false,
            };
            if !valid_mode
                || f.is_proof()
                || rest
                    .iter()
                    .any(|p| !p.ty.is_scalar() || p.ownership == Ownership::Inout)
                || self
                    .call_graph
                    .is_recursive(&word_hir::canonical_key(&f.crate_name, &f.name))
            {
                return false;
            }
            if self.projects_storage(f) {
                continue;
            }
            let Some((last, bindings)) = f.body.split_last() else {
                return false;
            };
            let mut origins = Origins::from([(receiver.local, Origin::new())]);
            let mut forward = |id, call: &HirExpr| {
                if !(1..)
                    .map_while(|i| crate::hir_view::child(Some(call), i))
                    .all(scalar_alias)
                {
                    return false;
                }
                let Some(target) = self.view.program.fn_by_def(id) else {
                    return false;
                };
                pending.push(target);
                true
            };
            for stmt in bindings {
                let HirStmtKind::Let {
                    local, ty, value, ..
                } = &stmt.kind
                else {
                    return false;
                };
                if ty.is_scalar() && scalar_alias(value) {
                    continue;
                }
                let Some(path) = self.project(value, &origins, &mut forward) else {
                    return false;
                };
                origins.insert(*local, path);
            }
            let HirStmtKind::Return(result) = &last.kind else {
                return false;
            };
            if result.ty != f.ret_ty
                || self
                    .project(result, &origins, &mut forward)
                    .is_none_or(|path| path.is_empty())
            {
                return false;
            }
        }
        true
    }

    fn origin(&self, expr: &HirExpr, origins: &Origins) -> Option<Origin> {
        self.project(expr, origins, &mut |id, _| {
            self.view
                .program
                .fn_by_def(id)
                .is_some_and(|f| self.owned_projection(f))
        })
    }

    fn project(
        &self,
        expr: &HirExpr,
        origins: &Origins,
        certify: &mut impl FnMut(DefId, &HirExpr) -> bool,
    ) -> Option<Origin> {
        match &expr.kind {
            HirExprKind::Var {
                res: HirVarRef::Local(local),
                ..
            } => origins.get(local).cloned(),
            HirExprKind::FieldAccess(base, field) => {
                let mut path = self.project(base, origins, certify)?;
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
            HirExprKind::ElemLoad { container, index } => {
                let HirTy::Array(item, _) = &container.ty else {
                    return None;
                };
                if **item != expr.ty || !scalar_alias(index) {
                    return None;
                }
                let mut path = self.project(container, origins, certify)?;
                path.push(Edge::Index);
                Some(path)
            }
            HirExprKind::Call {
                target: HirCallTarget::Direct(id, _),
                ..
            }
            | HirExprKind::MethodCall {
                target: HirCallTarget::Direct(id, _),
                ..
            } => {
                let base = crate::hir_view::child(Some(expr), 0)?;
                let mut path = self.project(base, origins, certify)?;
                let getter = self.view.program.fn_by_def(*id)?;
                if getter.ret_ty != expr.ty
                    || getter.params.first()?.ty != base.ty
                    || !certify(*id, expr)
                {
                    return None;
                }
                path.push(Edge::Projection(*id));
                Some(path)
            }
            _ => None,
        }
    }

    fn stable_stmt(&self, stmt: &HirStmtKind, separate: &[LocalId], in_loop: bool) -> bool {
        let stable_branch = |body: &[HirStmt]| {
            (!in_loop
                && body
                    .iter()
                    .any(|s| matches!(s.kind, HirStmtKind::Return(_))))
                || body
                    .iter()
                    .all(|s| self.stable_stmt(&s.kind, separate, in_loop))
        };
        match stmt {
            HirStmtKind::Let {
                ownership: Ownership::Inout,
                ty,
                ..
            } if ty.is_scalar() => false,
            HirStmtKind::Let { value, .. }
            | HirStmtKind::Return(value)
            | HirStmtKind::Expr(value)
            | HirStmtKind::GhostLet { value, .. } => self.stable_expr(value, None, separate),
            HirStmtKind::Assign { value, .. } if value.ty.is_scalar() => {
                self.stable_expr(value, None, separate)
            }
            HirStmtKind::FieldAssign {
                root: HirVarRef::Local(id),
                field_ty,
                value,
                ..
            } if field_ty.is_scalar() && separate.contains(id) => {
                self.stable_expr(value, None, separate)
            }
            HirStmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.stable_expr(cond, None, separate)
                    && stable_branch(then_body)
                    && stable_branch(else_body)
            }
            HirStmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => {
                self.stable_expr(cond, None, separate)
                    && test_prefix
                        .iter()
                        .chain(body)
                        .all(|s| self.stable_stmt(&s.kind, separate, true))
            }
            HirStmtKind::Match { scrutinee, arms }
            | HirStmtKind::LetMatch {
                scrutinee, arms, ..
            } => {
                self.stable_expr(scrutinee, None, separate)
                    && arms.iter().all(|arm| stable_branch(&arm.body))
            }
            HirStmtKind::Continue | HirStmtKind::Break => true,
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
                HirExprKind::StructLit { fields, .. }
                    if fields.iter().all(|(_, field)| field.ty.is_scalar()) => {}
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
                    Ownership::Copy => match &p.ty {
                        HirTy::Enum(id, _) => self.view.program.enum_by_def(*id)
                            .is_some_and(|decl| decl.drop.is_none()
                                && decl.variants.iter().all(|v| v.payload.is_none()))
                            || crate::hir_view::child(Some(call), i)
                                .is_some_and(|actual| self.owned_result(actual)),
                        ty => ty.is_scalar(),
                    },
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
