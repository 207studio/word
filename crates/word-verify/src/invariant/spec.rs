use super::*;
use crate::state::ConstVal;

const DEFINITION_LIMIT: usize = 8;
const EXPANSION_BUDGET: usize = 4096;

fn returned_definition(e: &Expr) -> Option<&Expr> {
    let is_ret = |x: &Expr| matches!(&x.kind, ExprKind::Var(n) if n == "ret");
    match &e.kind {
        ExprKind::BinOp(BinOp::And, l, r) => {
            returned_definition(l).or_else(|| returned_definition(r))
        }
        ExprKind::BinOp(BinOp::Eq, l, r) if is_ret(l) => Some(r),
        ExprKind::BinOp(BinOp::Eq, l, r) if is_ret(r) => Some(l),
        _ => None,
    }
}

struct Bindings<'a> {
    sig: &'a FnDecl,
    values: HashMap<&'a str, Expr>,
}

pub(crate) fn has_definition(f: &FnDecl) -> bool {
    f.is_ghost
        || crate::summary::pure_return(f).is_some()
            && !word_verify_contracts::recursive_postcondition(f)
}

fn mathematical_signature(f: &FnDecl) -> bool {
    f.is_ghost
        && f.ensures.is_empty()
        && f.requires.is_empty()
        && f.ret_refinement.is_none()
        && f.decreases.is_none()
        && f.type_params.is_empty()
        && matches!(f.ret_ty, Type::I64 | Type::Bool)
        && f.params.iter().all(|p| {
            matches!(p.ty, Type::I64 | Type::Bool)
                && p.refinement.is_none()
                && matches!(p.ownership, Ownership::Copy | Ownership::View)
        })
}

enum Purpose<'a> {
    Definition,
    Invariant,
    Congruence(&'a dyn Fn(&Expr) -> bool),
    Totality(&'a dyn Fn(&Expr) -> bool),
}

struct Expansion<'s, 'v, 'p> {
    cx: &'s UnitCx<'v, 'p>,
    inputs: Option<(&'s VerifyState, &'s HashMap<String, LinExpr>)>,
    active: Vec<(String, String)>,
    remaining: usize,
    in_definition: bool,
    replay: bool,
    purpose: Purpose<'s>,
}

impl<'s, 'v, 'p> Expansion<'s, 'v, 'p> {
    fn new(cx: &'s UnitCx<'v, 'p>) -> Self {
        Self {
            cx,
            inputs: None,
            active: Vec::new(),
            remaining: EXPANSION_BUDGET,
            in_definition: false,
            replay: false,
            purpose: Purpose::Definition,
        }
    }

    fn charge(&mut self, expr: &Expr) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        for child in children(expr) {
            self.charge(child)?;
        }
        Some(())
    }

    fn constructor(sig: &FnDecl) -> bool {
        let [Stmt {
            kind: StmtKind::Return(expr),
            ..
        }] = sig.body.as_slice()
        else {
            return false;
        };
        match (&sig.ret_ty, &expr.kind) {
            (Type::Enum(_), ExprKind::EnumVariant { .. }) => true,
            (Type::Struct(expected), ExprKind::StructLit { name, .. }) => name == expected,
            _ => false,
        }
    }

    fn call(
        &mut self,
        owner: &str,
        callee: &str,
        args: &[Expr],
        caller: Option<&Bindings<'_>>,
        depth: usize,
    ) -> Option<Expr> {
        if depth > DEFINITION_LIMIT {
            return None;
        }
        if caller.is_some_and(|b| b.values.contains_key(callee))
            || caller.is_none()
                && self
                    .inputs
                    .is_some_and(|(st, _)| st.var_types.contains_key(callee))
        {
            return None;
        }
        let sig = self.cx.view.sig_named(owner, callee)?;
        if self.replay && (sig.is_ghost || !sig.requires.is_empty() || sig.crate_name != owner) {
            return None;
        }
        let defined = has_definition(&sig);
        let contract = (!sig.is_ghost && !self.replay)
            .then(|| sig.ensures.iter().find_map(returned_definition))
            .flatten();
        let inline = defined && contract.is_none();
        if inline
            && !sig.is_ghost
            && self
                .cx
                .call_graph
                .is_recursive(&crate::fn_canonical_key(&sig))
        {
            return None;
        }
        if matches!(self.purpose, Purpose::Totality(_)) && !mathematical_signature(&sig) {
            return None;
        }
        if sig.ret_ownership != Ownership::Copy
            || sig.is_extern_c
            || sig.is_lemma
            || !sig.effects.is_empty()
            || !sig.requires.is_empty()
                && (!defined || !matches!(self.purpose, Purpose::Definition))
            || !(sig.ret_ty.is_integer()
                || sig.ret_ty == Type::Bool
                || inline
                    && !sig.is_ghost
                    && matches!(self.purpose, Purpose::Definition)
                    && Self::constructor(&sig))
            || sig.params.len() != args.len()
            || sig.params.iter().any(|p| {
                p.refinement.is_some()
                    || match p.ownership {
                        Ownership::View => false,
                        Ownership::Inout => true,
                        Ownership::Own if inline => true,
                        Ownership::Copy if sig.is_ghost && matches!(p.ty, Type::Array(..)) => false,
                        Ownership::Copy
                            if inline
                                && matches!(
                                    p.ty,
                                    Type::Struct(_) | Type::Enum(_) | Type::Generic { .. }
                                ) =>
                        {
                            self.cx.drop_info.is_move_only(&p.ty)
                        }
                        _ => !p.ty.is_integer() && p.ty != Type::Bool,
                    }
            })
        {
            return None;
        }
        let key = (sig.crate_name.clone(), sig.name.clone());
        if self.active.contains(&key) {
            return None;
        }
        let outer = self.in_definition;
        self.in_definition |= inline || defined && !matches!(self.purpose, Purpose::Invariant);
        let mut values = HashMap::new();
        for (p, arg) in sig.params.iter().zip(args) {
            let actual = self.expr(arg, owner, caller, depth + 1)?;
            values.insert(p.name.as_str(), actual);
        }
        self.active.push(key);
        let mut bindings = Bindings { sig: &sig, values };
        if !sig.requires.is_empty() {
            let (st, subst) = self.inputs?;
            for req in &sig.requires {
                let predicate = self.expr(req, &sig.crate_name, Some(&bindings), depth + 1)?;
                self.cx.proof_arithmetic(&predicate, st, subst)?;
                let goal = self.cx.expr_to_formula(&predicate, st, subst)?;
                self.cx.prove(&st.path_conds, &goal).ok()?;
            }
        }
        let returned;
        let body = if let Some(body) = contract {
            body
        } else if inline && !sig.is_ghost {
            returned = crate::summary::pure_return(&sig)?;
            returned.as_ref()
        } else if inline {
            let mut tail = sig.body.as_slice();
            while let Some((stmt, rest)) = tail.split_first() {
                let (name, ty, value) = match &stmt.kind {
                    StmtKind::Let {
                        name,
                        ty,
                        value,
                        ownership: Ownership::Copy,
                        refinement: None,
                    }
                    | StmtKind::GhostLet {
                        name,
                        ty,
                        value,
                        update: false,
                    } => (name, ty, value),
                    StmtKind::Return(_) => break,
                    StmtKind::Match { .. } | StmtKind::LetMatch { .. }
                        if !matches!(self.purpose, Purpose::Totality(_)) =>
                    {
                        break
                    }
                    _ => return None,
                };
                if matches!(self.purpose, Purpose::Totality(_))
                    && !matches!(ty, Type::I64 | Type::Bool | Type::Infer)
                {
                    return None;
                }
                let value = self.expr(value, &sig.crate_name, Some(&bindings), depth + 1)?;
                bindings.values.insert(name, value);
                tail = rest;
            }
            returned = crate::summary::pure_return_body(tail)?;
            returned.as_ref()
        } else {
            return None;
        };
        let result = self.expr(body, &sig.crate_name, Some(&bindings), depth + 1);
        self.active.pop();
        self.in_definition = outer;
        result
    }

    fn expr(
        &mut self,
        e: &Expr,
        owner: &str,
        scope: Option<&Bindings<'_>>,
        depth: usize,
    ) -> Option<Expr> {
        self.remaining = self.remaining.checked_sub(1)?;
        if scope.is_none()
            && self.in_definition
            && (matches!(e.kind, ExprKind::Index(..)) || crate::content::access(e).is_some())
            && !matches!(self.purpose, Purpose::Invariant)
        {
            let (st, subst) = self.inputs?;
            self.cx.proof_arithmetic(e, st, subst)?;
            self.cx.expr_to_lin(e, st, subst)?;
            self.charge(e)?;
            return Some(e.clone());
        }
        let kind = match &e.kind {
            ExprKind::Int(_) | ExprKind::SpecInt(_) | ExprKind::Bool(_) => e.kind.clone(),
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } if matches!(self.purpose, Purpose::Definition)
                && (word_ast::tuple_arity(name) == Some(fields.len())
                    || type_args.is_empty()
                        && self
                            .cx
                            .equality_fields(owner, &Type::Struct(name.clone()))
                            .is_some()) =>
            {
                ExprKind::StructLit {
                    name: name.clone(),
                    type_args: type_args.clone(),
                    fields: fields
                        .iter()
                        .map(|(key, value)| {
                            Some((key.clone(), self.expr(value, owner, scope, depth)?))
                        })
                        .collect::<Option<_>>()?,
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } if matches!(self.purpose, Purpose::Definition) => {
                let decl = self.cx.enums.get(enum_name)?.get(variant)?;
                if decl.payload.is_some() != payload.is_some() {
                    return None;
                }
                ExprKind::EnumVariant {
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    type_args: type_args.clone(),
                    payload: match payload {
                        Some(value) => Some(Box::new(self.expr(value, owner, scope, depth)?)),
                        None => None,
                    },
                }
            }
            ExprKind::UnOp(op, x) => {
                ExprKind::UnOp(*op, Box::new(self.expr(x, owner, scope, depth)?))
            }
            ExprKind::BinOp(op, l, r)
                if scope.is_none() && !self.in_definition
                    || matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                    || scope.is_none_or(|b| has_definition(b.sig))
                        && matches!(
                            op,
                            BinOp::Div
                                | BinOp::Mod
                                | BinOp::Eq
                                | BinOp::Ne
                                | BinOp::Lt
                                | BinOp::Le
                                | BinOp::Gt
                                | BinOp::Ge
                                | BinOp::And
                                | BinOp::Or
                        ) =>
            {
                let left = self.expr(l, owner, scope, depth)?;
                let right = self.expr(r, owner, scope, depth)?;
                if self.in_definition && matches!(op, BinOp::Div | BinOp::Mod) {
                    match right.pattern_integer() {
                        Some(0) => return None,
                        Some(_) => {}
                        None => match self.purpose {
                            Purpose::Congruence(check) | Purpose::Totality(check)
                                if check(&right) => {}
                            _ => return None,
                        },
                    }
                }
                ExprKind::BinOp(*op, Box::new(left), Box::new(right))
            }
            ExprKind::Var(name) if scope.is_some() => {
                if let Some(value) = scope?.values.get(name.as_str()) {
                    self.charge(value)?;
                    return Some(value.clone());
                }
                if name == "ret" {
                    return None;
                }
                if matches!(self.purpose, Purpose::Totality(_))
                    && !matches!(
                        self.cx.const_types.get(&self.cx.const_slot(owner, name)),
                        Some(Type::Bool | Type::I64)
                    )
                {
                    return None;
                }
                match self.cx.const_value(owner, name)? {
                    ConstVal::Int(v) => ExprKind::Int(i64::try_from(v).ok()?),
                    ConstVal::Bool(b) => ExprKind::Bool(b),
                    ConstVal::Float(_) => return None,
                }
            }
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                let scrutinee = Box::new(self.expr(cond, owner, scope, depth)?);
                let mut arms = Vec::with_capacity(2);
                for (test, branch) in [(true, then_body), (false, else_body)] {
                    let [Stmt {
                        kind: StmtKind::Expr(value),
                        span,
                    }] = branch.as_slice()
                    else {
                        return None;
                    };
                    arms.push(MatchArm {
                        origin: Default::default(),
                        pattern: Some(Expr {
                            kind: ExprKind::Bool(test),
                            span: cond.span,
                        }),
                        binding: None,
                        inout: false,
                        body: vec![Stmt {
                            kind: StmtKind::Expr(self.expr(value, owner, scope, depth)?),
                            span: *span,
                        }],
                    });
                }
                ExprKind::MatchExpr { scrutinee, arms }
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                let scrutinee = Box::new(self.expr(scrutinee, owner, scope, depth)?);
                if let (Some(outer), Some((en, tag, payload, args))) =
                    (scope, self.cx.payload_enum_ctor(&scrutinee))
                {
                    let (st, subst) = self.inputs?;
                    self.cx.proof_arithmetic(&scrutinee, st, subst)?;
                    let arm = crate::enum_eq::selected_arm(arms, en, tag, args)?;
                    let [Stmt {
                        kind: StmtKind::Expr(body),
                        ..
                    }] = arm.body.as_slice()
                    else {
                        return None;
                    };
                    let mut nested = Bindings {
                        sig: outer.sig,
                        values: outer.values.clone(),
                    };
                    if let Some(binding) = &arm.binding {
                        nested.values.insert(binding, payload?.clone());
                    }
                    return self.expr(body, owner, Some(&nested), depth);
                }
                let mut arms = arms.clone();
                for arm in &mut arms {
                    let [Stmt {
                        kind: StmtKind::Expr(body),
                        ..
                    }] = arm.body.as_mut_slice()
                    else {
                        return None;
                    };
                    if arm.inout {
                        return None;
                    }
                    if let Some(binding) = arm.binding.as_mut() {
                        let outer = scope?;
                        let fresh = format!("$match_bound_{}", self.remaining);
                        let mut nested = Bindings {
                            sig: outer.sig,
                            values: outer.values.clone(),
                        };
                        nested.values.insert(
                            binding,
                            Expr {
                                kind: ExprKind::Var(fresh.clone()),
                                span: e.span,
                            },
                        );
                        *body = self.expr(body, owner, Some(&nested), depth)?;
                        *binding = fresh;
                    } else {
                        *body = self.expr(body, owner, scope, depth)?;
                    }
                }
                ExprKind::MatchExpr { scrutinee, arms }
            }
            ExprKind::FieldAccess(base, field) => {
                let base = self.expr(base, owner, scope, depth)?;
                if let ExprKind::StructLit { fields, .. } = base.kind {
                    return fields
                        .into_iter()
                        .find(|(name, _)| name == field)
                        .map(|(_, value)| value);
                }
                field_path(&base)?;
                ExprKind::FieldAccess(Box::new(base), field.clone())
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } if matches!(self.purpose, Purpose::Invariant) && is_spec_collection_call(callee)
                || matches!(
                    word_hir::IntrinsicKind::from_name(callee),
                    word_hir::IntrinsicKind::Min | word_hir::IntrinsicKind::Max
                ) && self.cx.view.sig_named(owner, callee).is_none()
                    && self.inputs.is_none_or(|(st, _)| {
                        self.cx.view.sig_named(&st.crate_name, callee).is_none()
                    }) =>
            {
                ExprKind::Call {
                    callee: callee.clone(),
                    args: args
                        .iter()
                        .map(|arg| self.expr(arg, owner, scope, depth))
                        .collect::<Option<_>>()?,
                    type_args: type_args.clone(),
                }
            }
            ExprKind::Index(base, index)
                if matches!(self.purpose, Purpose::Invariant)
                    || matches!(self.purpose, Purpose::Definition)
                        && scope.is_some_and(|s| s.sig.is_ghost) =>
            {
                ExprKind::Index(
                    Box::new(self.expr(base, owner, scope, depth)?),
                    Box::new(self.expr(index, owner, scope, depth)?),
                )
            }
            ExprKind::Quantifier {
                forall,
                binder,
                lower,
                upper,
                inclusive,
                body,
            } if matches!(self.purpose, Purpose::Definition)
                && scope.is_some_and(|s| s.sig.is_ghost) =>
            {
                let outer = scope?;
                let fresh = format!("$ghost_bound_{}", self.remaining);
                let mut nested = Bindings {
                    sig: outer.sig,
                    values: outer.values.clone(),
                };
                nested.values.insert(
                    binder,
                    Expr {
                        kind: ExprKind::Var(fresh.clone()),
                        span: e.span,
                    },
                );
                ExprKind::Quantifier {
                    forall: *forall,
                    binder: fresh,
                    lower: Box::new(self.expr(lower, owner, scope, depth)?),
                    upper: Box::new(self.expr(upper, owner, scope, depth)?),
                    inclusive: *inclusive,
                    body: Box::new(self.expr(body, owner, Some(&nested), depth)?),
                }
            }
            ExprKind::Quantifier {
                forall,
                binder,
                lower,
                upper,
                inclusive,
                body,
            } if matches!(self.purpose, Purpose::Invariant) && scope.is_none() => {
                ExprKind::Quantifier {
                    forall: *forall,
                    binder: binder.clone(),
                    lower: Box::new(self.expr(lower, owner, scope, depth)?),
                    upper: Box::new(self.expr(upper, owner, scope, depth)?),
                    inclusive: *inclusive,
                    body: Box::new(self.expr(body, owner, scope, depth)?),
                }
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } if args.is_empty()
                && matches!(callee.as_str(), "mem.size_of" | "mem.align_of")
                && self.cx.view.sig_named(owner, callee).is_none() =>
            {
                let [ty] = type_args.as_slice() else {
                    return None;
                };
                let value = crate::intrinsics::layout_value(self.cx.layouts.as_ref()?, callee, ty)?;
                ExprKind::Int(i64::try_from(value).ok()?)
            }
            ExprKind::Call { callee, args, .. }
                if scope.is_some() || !matches!(callee.as_str(), "slice.len" | "str.len") =>
            {
                return self.call(owner, callee, args, scope, depth);
            }
            ExprKind::Var(_) => e.kind.clone(),
            _ if scope.is_none() && !self.in_definition => e.kind.clone(),
            _ => return None,
        };
        Some(Expr { kind, span: e.span })
    }
}

impl UnitCx<'_, '_> {
    fn nonzero_divisor(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> bool {
        self.expr_to_lin(e, st, subst).is_some_and(|v| {
            self.prove(&st.path_conds, &Formula::ne(v, LinExpr::constant(0)))
                .is_ok()
        })
    }

    pub(crate) fn is_total_ghost(&self, f: &FnDecl, st: &VerifyState) -> bool {
        if !mathematical_signature(f) {
            return false;
        }
        let args: Vec<_> = f
            .params
            .iter()
            .map(|p| Expr {
                kind: ExprKind::Var(p.name.clone()),
                span: p.span,
            })
            .collect();
        let subst = HashMap::new();
        let check = |e: &Expr| self.nonzero_divisor(e, st, &subst);
        let mut expansion = Expansion::new(self);
        expansion.purpose = Purpose::Totality(&check);
        expansion
            .call(&f.crate_name, &f.name, &args, None, 0)
            .is_some()
    }

    pub(crate) fn replay_expression(&self, f: &FnDecl, expr: &Expr) -> Option<Expr> {
        let mut entry = VerifyState::new();
        entry.crate_name.clone_from(&f.crate_name);
        let subst = HashMap::new();
        let mut expansion = Expansion::new(self);
        expansion.inputs = Some((&entry, &subst));
        expansion.replay = true;
        expansion.expr(expr, &f.crate_name, None, 0)
    }

    pub(crate) fn inline_return_call(&self, f: &FnDecl) -> Option<FnDecl> {
        let [Stmt {
            kind: StmtKind::Return(expr),
            ..
        }] = f.body.as_slice()
        else {
            return None;
        };
        let ExprKind::Call { callee, args, .. } = &expr.kind else {
            return None;
        };
        if !f.ret_ty.is_integer()
            || self.view.sig_named(&f.crate_name, callee).is_none()
            || !args.iter().any(|e| {
                matches!(
                    e.kind,
                    ExprKind::Call { .. }
                        | ExprKind::EnumVariant { .. }
                        | ExprKind::StructLit { .. }
                )
            })
        {
            return None;
        }
        let value = self.replay_expression(f, expr)?;
        let mut replay = f.clone();
        replay.body[0].kind = StmtKind::Return(value);
        Some(replay)
    }

    pub(crate) fn definition_of(
        &self,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        callee: &str,
        args: &[Expr],
        depth: usize,
    ) -> Option<Expr> {
        let mut expansion = Expansion::new(self);
        expansion.inputs = Some((st, subst));
        expansion.call(&st.crate_name, callee, args, None, depth)
    }

    pub(super) fn expand_calls(&self, e: &Expr, owner: &str, depth: usize) -> Option<Expr> {
        let mut expansion = Expansion::new(self);
        expansion.purpose = Purpose::Invariant;
        expansion.expr(e, owner, None, depth)
    }

    pub(crate) fn spec_call_bool(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<(Formula, Formula)> {
        let ExprKind::Call { callee, args, .. } = &e.kind else {
            return None;
        };
        let sig = self.view.sig_named(&st.crate_name, callee)?;
        if !has_definition(&sig) || sig.ret_ty != Type::Bool {
            return None;
        }
        let body = self.definition_of(st, subst, callee, args, 0)?;
        self.bool_meaning_of(&body, st, subst)
    }

    pub(crate) fn spec_congruence(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<(Formula, Formula)> {
        let ExprKind::BinOp(op @ (BinOp::Eq | BinOp::Ne), l, r) = &e.kind else {
            return None;
        };
        let (
            ExprKind::Call {
                callee,
                args,
                type_args,
            },
            ExprKind::Call {
                callee: other,
                args: rhs,
                type_args: other_types,
            },
        ) = (&l.kind, &r.kind)
        else {
            return None;
        };
        if callee != other || type_args != other_types {
            return None;
        }
        let sig = self.view.sig_named(&st.crate_name, callee)?;
        if !has_definition(&sig)
            || sig
                .params
                .iter()
                .any(|p| !p.ty.is_integer() && p.ty != Type::Bool)
        {
            return None;
        }
        let check = |e: &Expr| self.nonzero_divisor(e, st, subst);
        let mut expansion = Expansion::new(self);
        expansion.inputs = Some((st, subst));
        expansion.purpose = Purpose::Congruence(&check);
        for actuals in [args, rhs] {
            expansion.call(&st.crate_name, callee, actuals, None, 0)?;
        }
        for (a, b) in args.iter().zip(rhs) {
            self.proof_arithmetic(a, st, subst)?;
            self.proof_arithmetic(b, st, subst)?;
            let eq = Expr {
                kind: ExprKind::BinOp(BinOp::Eq, Box::new(a.clone()), Box::new(b.clone())),
                span: e.span,
            };
            let goal = self.expr_to_formula(&eq, st, subst)?;
            self.prove(&st.path_conds, &goal).ok()?;
        }
        Some(if *op == BinOp::Eq {
            (Formula::True, Formula::False)
        } else {
            (Formula::False, Formula::True)
        })
    }
}
