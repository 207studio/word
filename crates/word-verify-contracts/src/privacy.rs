use crate::{
    build_field_access_expr, contract_child_exprs, field_path, subst_inv_ty, Bindings,
    ContractIssue, Contracts, ItemIssue,
};
use std::collections::HashMap;
use word_ast::ast::*;

type Operand<'e> = (Option<&'e Type>, &'e Expr);
type Comparison<'s> =
    dyn Fn(BinOp, Operand<'_>, Operand<'_>) -> Option<(String, &'static str)> + 's;
pub struct Queries<'s> {
    pub typed: &'s dyn Fn(&Expr) -> Option<Type>,
    pub comparison: &'s Comparison<'s>,
}
pub(crate) struct Privacy<'s, 'p> {
    contracts: Contracts<'s, 'p>,
    pub(crate) queries: Queries<'s>,
    issues: Vec<ContractIssue>,
}

impl<'s, 'p> std::ops::Deref for Privacy<'s, 'p> {
    type Target = Contracts<'s, 'p>;
    fn deref(&self) -> &Self::Target {
        &self.contracts
    }
}

impl Contracts<'_, '_> {
    pub fn check_privacy(
        &self,
        f: &FnDecl,
        vars: &Bindings,
        ret_ty: &Type,
        v_ty: Option<&Type>,
        expr: &Expr,
        queries: Queries<'_>,
    ) -> Vec<ContractIssue> {
        let mut check = Privacy {
            contracts: *self,
            queries,
            issues: Vec::new(),
        };
        check.check_contract_opaque_privacy_with_v(f, vars, ret_ty, v_ty, expr);
        check.issues
    }
}

impl Privacy<'_, '_> {
    fn issue(
        &mut self,
        code: &'static str,
        span: &Span,
        message: String,
        contract: Option<String>,
        hint: String,
    ) {
        self.issues.push(ContractIssue {
            code,
            span: *span,
            message,
            contract,
            hint,
        });
    }

    fn check_contract_opaque_privacy_with_v(
        &mut self,
        f: &FnDecl,
        st: &Bindings,
        ret_ty: &Type,
        v_ty: Option<&Type>,
        root_expr: &Expr,
    ) {
        let mut work: Vec<&Expr> = vec![root_expr];
        while let Some(expr) = work.pop() {
            if let Some(spec) = expr.range_spec() {
                for bound in [spec.lower, spec.upper] {
                    self.check_contract_opaque_privacy_with_v(f, st, ret_ty, None, bound);
                }
                continue;
            }
            if let Some(path) = field_path(expr) {
                let mut parts = path.split('.');
                if let Some(root) = parts.next() {
                    let mut cur_ty = if root == "v" {
                        v_ty.cloned().or_else(|| st.get(root).cloned())
                    } else if root == "ret" {
                        Some(ret_ty.clone())
                    } else {
                        st.get(root).cloned()
                    };
                    for seg in parts {
                        let (sname, targs) = match cur_ty.clone() {
                            Some(Type::Struct(n)) => (n, Vec::new()),
                            Some(Type::Generic { name, args }) => (name, args),
                            _ => break,
                        };
                        let Some(decl) = self.struct_decl(&f.crate_name, &sname) else {
                            break;
                        };
                        let map: HashMap<String, Type> =
                            decl.type_params.iter().cloned().zip(targs).collect();
                        if let Some(m) = decl.models.iter().find(|m| m.name == seg) {
                            cur_ty = Some(subst_inv_ty(&m.ty, &map));
                            continue;
                        }
                        if decl.is_opaque
                            && !decl.crate_name.is_empty()
                            && !f.crate_name.is_empty()
                            && decl.crate_name != f.crate_name
                            && decl.fields.iter().any(|(n, _)| n == seg)
                        {
                            self.issue(
                                "E_OPAQUE_FIELD_IN_CONTRACT",
                                &expr.span,
                                format!(
                                    "contract in '{}' accesses private field `{}` of opaque struct `{}` from crate `{}`",
                                    f.name, seg, decl.name, decl.crate_name
                                ),
                                Some(format!("`{}` fields are private outside `{}`", decl.name, decl.crate_name)),
                                format!("expose a `model` property on `{}` and reference it instead of `.{}`", decl.name, seg),
                            );
                            break;
                        }
                        cur_ty = decl
                            .fields
                            .iter()
                            .find(|(n, _)| n == seg)
                            .map(|(_, t)| subst_inv_ty(t, &map));
                    }
                }
                continue;
            }
            if let ExprKind::FieldAccess(base, seg) = &expr.kind {
                if let Some(bty) = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, base) {
                    let sname = match bty {
                        Type::Struct(n) | Type::Generic { name: n, .. } => Some(n),
                        _ => None,
                    };
                    if let Some(sname) = sname {
                        if let Some(decl) = self.struct_decl(&f.crate_name, &sname) {
                            if !decl.models.iter().any(|m| m.name == *seg)
                                && decl.is_opaque
                                && !decl.crate_name.is_empty()
                                && !f.crate_name.is_empty()
                                && decl.crate_name != f.crate_name
                                && decl.fields.iter().any(|(n, _)| n == seg)
                            {
                                self.issue(
                                    "E_OPAQUE_FIELD_IN_CONTRACT",
                                    &expr.span,
                                    format!(
                                        "contract in '{}' accesses private field `{}` of opaque struct `{}` from crate `{}`",
                                        f.name, seg, decl.name, decl.crate_name
                                    ),
                                    Some(format!("`{}` fields are private outside `{}`", decl.name, decl.crate_name)),
                                    format!("expose a `model` property on `{}` and reference it instead of `.{}`", decl.name, seg),
                                );
                                continue;
                            }
                        }
                    }
                }
            }
            if let ExprKind::BinOp(
                op @ (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
                l,
                r,
            ) = &expr.kind
            {
                let lty = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, l);
                let rty = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, r);
                if let Some((why, hint)) =
                    (self.queries.comparison)(*op, (lty.as_ref(), l), (rty.as_ref(), r))
                {
                    self.issue(
                        "E_TYPE_MISMATCH",
                        &expr.span,
                        format!("`{}`: {}", expr.to_source(), why),
                        None,
                        hint.into(),
                    );
                }
            }
            match &expr.kind {
                ExprKind::IfExpr {
                    cond,
                    then_body,
                    else_body,
                } => {
                    work.push(cond);
                    self.check_contract_stmts_opaque_privacy(f, st, ret_ty, v_ty, then_body);
                    self.check_contract_stmts_opaque_privacy(f, st, ret_ty, v_ty, else_body);
                }
                ExprKind::MatchExpr { scrutinee, arms } => {
                    work.push(scrutinee);
                    let scr_ty = self.infer_contract_expr_ty(f, st, ret_ty, v_ty, scrutinee);
                    for a in arms {
                        if let Some(p) = &a.pattern {
                            work.push(p);
                        }
                        let mut arm_st = st.clone();
                        self.bind_contract_arm_payload(
                            &f.crate_name,
                            &mut arm_st,
                            scr_ty.as_ref(),
                            a,
                        );
                        self.check_contract_stmts_opaque_privacy(f, &arm_st, ret_ty, v_ty, &a.body);
                    }
                }
                _ => {
                    let mut sub = Vec::new();
                    contract_child_exprs(expr, &mut sub);
                    work.extend(sub.into_iter().rev());
                }
            }
        }
    }

    pub(super) fn check_contract_stmts_opaque_privacy(
        &mut self,
        f: &FnDecl,
        st: &Bindings,
        ret_ty: &Type,
        v_ty: Option<&Type>,
        stmts: &[Stmt],
    ) -> Bindings {
        let mut local_st = st.clone();
        for s in stmts {
            match &s.kind {
                StmtKind::GhostLet {
                    name,
                    ty,
                    value,
                    update,
                } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, value);
                    if !update {
                        local_st.insert(name.clone(), ty.clone());
                    }
                }
                StmtKind::Let {
                    name,
                    ty,
                    refinement,
                    value,
                    ..
                } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, value);
                    let eff = if *ty == Type::Infer {
                        self.infer_contract_expr_ty(f, &local_st, ret_ty, v_ty, value)
                            .unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local_st.insert(name.clone(), eff.clone());
                    if let Some(r) = refinement {
                        self.check_contract_opaque_privacy_with_v(
                            f,
                            &local_st,
                            ret_ty,
                            Some(&eff),
                            r,
                        );
                    }
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    refinement,
                    scrutinee,
                    arms,
                    ..
                } => {
                    self.check_contract_opaque_privacy_with_v(
                        f, &local_st, ret_ty, v_ty, scrutinee,
                    );
                    let scr_ty = self.infer_contract_expr_ty(f, &local_st, ret_ty, v_ty, scrutinee);
                    let mut inferred = None;
                    for a in arms {
                        if let Some(p) = &a.pattern {
                            self.check_contract_opaque_privacy_with_v(
                                f, &local_st, ret_ty, v_ty, p,
                            );
                        }
                        let mut arm_st = local_st.clone();
                        self.bind_contract_arm_payload(
                            &f.crate_name,
                            &mut arm_st,
                            scr_ty.as_ref(),
                            a,
                        );
                        self.check_contract_stmts_opaque_privacy(f, &arm_st, ret_ty, v_ty, &a.body);
                        if inferred.is_none() {
                            inferred =
                                self.infer_contract_block_ty(f, &arm_st, ret_ty, v_ty, &a.body);
                        }
                    }
                    let eff = if *ty == Type::Infer {
                        inferred.unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local_st.insert(name.clone(), eff.clone());
                    if let Some(r) = refinement {
                        self.check_contract_opaque_privacy_with_v(
                            f,
                            &local_st,
                            ret_ty,
                            Some(&eff),
                            r,
                        );
                    }
                }
                StmtKind::Assign { value, .. } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, value);
                }
                StmtKind::PlaceAssign { target, value } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, target);
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, value);
                }
                StmtKind::FieldAssign {
                    target,
                    fields,
                    value,
                } => {
                    let lhs = build_field_access_expr(target, None, fields, s.span);
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, &lhs);
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, value);
                }
                StmtKind::IndexAssign {
                    array,
                    fields,
                    index,
                    value,
                } => {
                    let lhs = build_field_access_expr(array, Some(index), fields, s.span);
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, &lhs);
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, value);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, cond);
                    self.check_contract_stmts_opaque_privacy(f, &local_st, ret_ty, v_ty, then_body);
                    self.check_contract_stmts_opaque_privacy(f, &local_st, ret_ty, v_ty, else_body);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.check_contract_opaque_privacy_with_v(
                        f, &local_st, ret_ty, v_ty, scrutinee,
                    );
                    let scr_ty = self.infer_contract_expr_ty(f, &local_st, ret_ty, v_ty, scrutinee);
                    for a in arms {
                        if let Some(p) = &a.pattern {
                            self.check_contract_opaque_privacy_with_v(
                                f, &local_st, ret_ty, v_ty, p,
                            );
                        }
                        let mut arm_st = local_st.clone();
                        self.bind_contract_arm_payload(
                            &f.crate_name,
                            &mut arm_st,
                            scr_ty.as_ref(),
                            a,
                        );
                        self.check_contract_stmts_opaque_privacy(f, &arm_st, ret_ty, v_ty, &a.body);
                    }
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    for inv in invariants {
                        self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, inv);
                    }
                    if let Some(dec) = decreases {
                        self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, dec);
                    }
                    let test_st = self.check_contract_stmts_opaque_privacy(
                        f,
                        &local_st,
                        ret_ty,
                        v_ty,
                        test_prefix,
                    );
                    self.check_contract_opaque_privacy_with_v(f, &test_st, ret_ty, v_ty, cond);
                    self.check_contract_stmts_opaque_privacy(f, &local_st, ret_ty, v_ty, body);
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.check_contract_opaque_privacy_with_v(f, &local_st, ret_ty, v_ty, e);
                }
                StmtKind::Continue
                | StmtKind::Break
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
        local_st
    }
}

impl Contracts<'_, '_> {
    pub(super) fn check_struct_expr_opaque_privacy(
        &self,
        owner: &StructDecl,
        expr: &Expr,
        errs: &mut Vec<ItemIssue>,
    ) {
        self.check_struct_expr_opaque_privacy_with_locals(owner, &HashMap::new(), expr, errs);
    }

    fn check_struct_expr_opaque_privacy_with_locals(
        &self,
        owner: &StructDecl,
        locals: &HashMap<String, Type>,
        expr: &Expr,
        errs: &mut Vec<ItemIssue>,
    ) {
        if let Some(path) = field_path(expr) {
            let mut parts = path.split('.');
            if let Some(root) = parts.next() {
                let mut cur_ty = locals.get(root).cloned().or_else(|| {
                    owner
                        .fields
                        .iter()
                        .find(|(f, _)| f == root)
                        .map(|(_, t)| t.clone())
                });
                for seg in parts {
                    let (sname, targs) = match cur_ty.clone() {
                        Some(Type::Struct(n)) => (n, Vec::new()),
                        Some(Type::Generic { name, args }) => (name, args),
                        _ => break,
                    };
                    let Some(decl) = self.struct_decl(&owner.crate_name, &sname) else {
                        break;
                    };
                    let map: HashMap<String, Type> =
                        decl.type_params.iter().cloned().zip(targs).collect();
                    if let Some(m) = decl.models.iter().find(|m| m.name == seg) {
                        cur_ty = Some(subst_inv_ty(&m.ty, &map));
                        continue;
                    }
                    if decl.is_opaque
                        && !decl.crate_name.is_empty()
                        && !owner.crate_name.is_empty()
                        && decl.crate_name != owner.crate_name
                        && decl.fields.iter().any(|(n, _)| n == seg)
                    {
                        errs.push((
                            "E_OPAQUE_FIELD_IN_CONTRACT",
                            owner.name.clone(),
                            owner.crate_name.clone(),
                            expr.span,
                            format!(
                                "struct `{}` contract/model accesses private field `{}` of opaque struct `{}` from crate `{}`",
                                owner.name, seg, decl.name, decl.crate_name
                            ),
                        ));
                        return;
                    }
                    cur_ty = decl
                        .fields
                        .iter()
                        .find(|(n, _)| n == seg)
                        .map(|(_, t)| subst_inv_ty(t, &map));
                }
            }
            return;
        }
        if let ExprKind::FieldAccess(base, seg) = &expr.kind {
            if let Some(bty) = self.infer_struct_expr_ty(owner, locals, base) {
                let sname = match bty {
                    Type::Struct(n) | Type::Generic { name: n, .. } => Some(n),
                    _ => None,
                };
                if let Some(sname) = sname {
                    if let Some(decl) = self.struct_decl(&owner.crate_name, &sname) {
                        if !decl.models.iter().any(|m| m.name == *seg)
                            && decl.is_opaque
                            && !decl.crate_name.is_empty()
                            && !owner.crate_name.is_empty()
                            && decl.crate_name != owner.crate_name
                            && decl.fields.iter().any(|(n, _)| n == seg)
                        {
                            errs.push((
                                "E_OPAQUE_FIELD_IN_CONTRACT",
                                owner.name.clone(),
                                owner.crate_name.clone(),
                                expr.span,
                                format!(
                                    "struct `{}` contract/model accesses private field `{}` of opaque struct `{}` from crate `{}`",
                                    owner.name, seg, decl.name, decl.crate_name
                                ),
                            ));
                            return;
                        }
                    }
                }
            }
        }
        match &expr.kind {
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.check_struct_expr_opaque_privacy_with_locals(owner, locals, cond, errs);
                self.check_struct_stmts_opaque_privacy(owner, locals, then_body, errs);
                self.check_struct_stmts_opaque_privacy(owner, locals, else_body, errs);
                return;
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.check_struct_expr_opaque_privacy_with_locals(owner, locals, scrutinee, errs);
                let scr_ty = self.infer_struct_expr_ty(owner, locals, scrutinee);
                for a in arms {
                    if let Some(p) = &a.pattern {
                        self.check_struct_expr_opaque_privacy_with_locals(owner, locals, p, errs);
                    }
                    let mut arm_locals = locals.clone();
                    self.bind_contract_arm_payload(
                        &owner.crate_name,
                        &mut arm_locals,
                        scr_ty.as_ref(),
                        a,
                    );
                    self.check_struct_stmts_opaque_privacy(owner, &arm_locals, &a.body, errs);
                }
                return;
            }
            _ => {}
        }
        let mut sub = Vec::new();
        contract_child_exprs(expr, &mut sub);
        for c in sub {
            self.check_struct_expr_opaque_privacy_with_locals(owner, locals, c, errs);
        }
    }

    pub(super) fn check_struct_stmts_opaque_privacy(
        &self,
        owner: &StructDecl,
        locals: &HashMap<String, Type>,
        stmts: &[Stmt],
        errs: &mut Vec<ItemIssue>,
    ) -> HashMap<String, Type> {
        let mut local = locals.clone();
        for s in stmts {
            match &s.kind {
                StmtKind::GhostLet {
                    name,
                    ty,
                    value,
                    update,
                } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, value, errs);
                    if !update {
                        local.insert(name.clone(), ty.clone());
                    }
                }
                StmtKind::Let {
                    name,
                    ty,
                    refinement,
                    value,
                    ..
                } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, value, errs);
                    let eff = if *ty == Type::Infer {
                        self.infer_struct_expr_ty(owner, &local, value)
                            .unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local.insert(name.clone(), eff.clone());
                    if let Some(r) = refinement {
                        let mut ref_local = local.clone();
                        ref_local.insert("v".to_string(), eff);
                        self.check_struct_expr_opaque_privacy_with_locals(
                            owner, &ref_local, r, errs,
                        );
                    }
                }
                StmtKind::LetMatch {
                    name,
                    ty,
                    refinement,
                    scrutinee,
                    arms,
                    ..
                } => {
                    self.check_struct_expr_opaque_privacy_with_locals(
                        owner, &local, scrutinee, errs,
                    );
                    let scr_ty = self.infer_struct_expr_ty(owner, &local, scrutinee);
                    let mut inferred = None;
                    for a in arms {
                        if let Some(p) = &a.pattern {
                            self.check_struct_expr_opaque_privacy_with_locals(
                                owner, &local, p, errs,
                            );
                        }
                        let mut arm_locals = local.clone();
                        self.bind_contract_arm_payload(
                            &owner.crate_name,
                            &mut arm_locals,
                            scr_ty.as_ref(),
                            a,
                        );
                        self.check_struct_stmts_opaque_privacy(owner, &arm_locals, &a.body, errs);
                        if inferred.is_none() {
                            inferred = self.infer_struct_block_ty(owner, &arm_locals, &a.body);
                        }
                    }
                    let eff = if *ty == Type::Infer {
                        inferred.unwrap_or(Type::Infer)
                    } else {
                        ty.clone()
                    };
                    local.insert(name.clone(), eff.clone());
                    if let Some(r) = refinement {
                        let mut ref_local = local.clone();
                        ref_local.insert("v".to_string(), eff);
                        self.check_struct_expr_opaque_privacy_with_locals(
                            owner, &ref_local, r, errs,
                        );
                    }
                }
                StmtKind::Assign { value, .. } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, value, errs);
                }
                StmtKind::PlaceAssign { target, value } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, target, errs);
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, value, errs);
                }
                StmtKind::FieldAssign {
                    target,
                    fields,
                    value,
                } => {
                    let lhs = build_field_access_expr(target, None, fields, s.span);
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, &lhs, errs);
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, value, errs);
                }
                StmtKind::IndexAssign {
                    array,
                    fields,
                    index,
                    value,
                } => {
                    let lhs = build_field_access_expr(array, Some(index), fields, s.span);
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, &lhs, errs);
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, value, errs);
                }
                StmtKind::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, cond, errs);
                    self.check_struct_stmts_opaque_privacy(owner, &local, then_body, errs);
                    self.check_struct_stmts_opaque_privacy(owner, &local, else_body, errs);
                }
                StmtKind::Match { scrutinee, arms } => {
                    self.check_struct_expr_opaque_privacy_with_locals(
                        owner, &local, scrutinee, errs,
                    );
                    let scr_ty = self.infer_struct_expr_ty(owner, &local, scrutinee);
                    for a in arms {
                        if let Some(p) = &a.pattern {
                            self.check_struct_expr_opaque_privacy_with_locals(
                                owner, &local, p, errs,
                            );
                        }
                        let mut arm_locals = local.clone();
                        self.bind_contract_arm_payload(
                            &owner.crate_name,
                            &mut arm_locals,
                            scr_ty.as_ref(),
                            a,
                        );
                        self.check_struct_stmts_opaque_privacy(owner, &arm_locals, &a.body, errs);
                    }
                }
                StmtKind::While {
                    test_prefix,
                    cond,
                    invariants,
                    decreases,
                    body,
                } => {
                    for inv in invariants {
                        self.check_struct_expr_opaque_privacy_with_locals(owner, &local, inv, errs);
                    }
                    if let Some(dec) = decreases {
                        self.check_struct_expr_opaque_privacy_with_locals(owner, &local, dec, errs);
                    }
                    let test_locals =
                        self.check_struct_stmts_opaque_privacy(owner, &local, test_prefix, errs);
                    self.check_struct_expr_opaque_privacy_with_locals(
                        owner,
                        &test_locals,
                        cond,
                        errs,
                    );
                    self.check_struct_stmts_opaque_privacy(owner, &local, body, errs);
                }
                StmtKind::Return(e) | StmtKind::Expr(e) => {
                    self.check_struct_expr_opaque_privacy_with_locals(owner, &local, e, errs);
                }
                StmtKind::Continue
                | StmtKind::Break
                | StmtKind::Transition { .. }
                | StmtKind::Consume { .. } => {}
            }
        }
        local
    }
}
