use std::collections::{BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

use crate::state::{single_var, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;

pub(crate) use word_verify_logic::payload::payload_var;

pub(crate) enum PayloadValue {
    Unused,
    Unknown,
    Int(LinExpr),
    Bool(Formula, Formula),
}

enum PatternValue {
    Linear(LinExpr),
    Bool(crate::facts::Meaning),
    Float(crate::float_order::FloatValue),
}

fn enum_name_of(ty: &Type) -> Option<(&str, &[Type])> {
    match ty {
        Type::Enum(n) => Some((n, &[])),
        Type::Generic { name, args } => Some((name, args)),
        _ => None,
    }
}

pub(crate) fn selected_arm<'a>(
    arms: &'a [MatchArm],
    en: &str,
    tag: &str,
    args: &[Type],
) -> Option<&'a MatchArm> {
    for arm in arms {
        if arm.inout {
            return None;
        }
        match arm.pattern.as_ref().map(|p| &p.kind) {
            Some(ExprKind::EnumVariant {
                enum_name,
                variant,
                type_args,
                payload: None,
            }) if (enum_name.is_empty() || enum_name == en)
                && (type_args.is_empty() || type_args == args) =>
            {
                if variant == tag {
                    return Some(arm);
                }
            }
            None => return Some(arm),
            _ => return None,
        }
    }
    None
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn is_payload_enum(&self, name: &str) -> bool {
        self.enums
            .get(name)
            .is_some_and(|v| v.values().any(|d| d.payload.is_some()))
    }

    pub(crate) fn bind_local_value(
        &self,
        st: &mut VerifyState,
        ssa: &str,
        value: &LinExpr,
        ty: Option<&Type>,
    ) {
        st.bind_value(ssa, value);
        if ty.is_some_and(|ty| self.is_payload_enum_ty(ty)) {
            if let Some(payload) = payload_var(value) {
                st.bind_value(&format!("{ssa}!p"), &payload);
            }
        }
    }

    pub(crate) fn is_payload_enum_ty(&self, ty: &Type) -> bool {
        enum_name_of(ty).is_some_and(|(n, _)| self.is_payload_enum(n))
    }

    pub(crate) fn is_comparable_payload(&self, ty: &Type) -> bool {
        ty.is_numeric()
            || matches!(ty, Type::Bool | Type::Unit)
            || matches!(ty, Type::Enum(n) if self.enums.contains_key(n) && !self.is_payload_enum(n))
    }

    pub(crate) fn payload_enum_ctor<'e>(
        &self,
        e: &'e Expr,
    ) -> Option<(&'e str, &'e str, Option<&'e Expr>, &'e [Type])> {
        let ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            type_args,
        } = &e.kind
        else {
            return None;
        };
        self.is_payload_enum(enum_name).then_some((
            enum_name.as_str(),
            variant.as_str(),
            payload.as_deref(),
            type_args.as_slice(),
        ))
    }

    pub(crate) fn enum_comparison_error(
        &self,
        crate_name: &str,
        op: BinOp,
        (lty, l): (Option<&Type>, &Expr),
        (rty, r): (Option<&Type>, &Expr),
        contract: bool,
    ) -> Option<(String, &'static str)> {
        let payload_side = |ty: Option<&Type>, e: &Expr| {
            ty.is_some_and(|t| self.is_payload_enum_ty(t)) || self.payload_enum_ctor(e).is_some()
        };
        if !payload_side(lty, l) && !payload_side(rty, r) {
            return None;
        }
        if !matches!(op, BinOp::Eq | BinOp::Ne) {
            return Some((
                "enums with payloads have no ordering".to_string(),
                "use `match` to inspect the value",
            ));
        }
        if self.payload_enum_ctor(l).is_none() && self.payload_enum_ctor(r).is_none() {
            return Some((
                "two enum values with payloads cannot be compared".to_string(),
                "use `match` to compare the values",
            ));
        }
        for (ctor, other) in [(l, rty), (r, lty)] {
            let Some((ename, variant, Some(_), own_args)) = self.payload_enum_ctor(ctor) else {
                continue;
            };
            let Some(raw) = self
                .enums
                .get(ename)
                .and_then(|m| m.get(variant))
                .and_then(|v| v.payload.clone())
            else {
                continue;
            };
            let other_args = other
                .and_then(enum_name_of)
                .map(|(_, a)| a)
                .filter(|a| !a.is_empty());
            let ty =
                self.subst_enum_payload(crate_name, ename, other_args.unwrap_or(own_args), &raw);
            let ty = match ty {
                Type::Struct(n) if self.enums.contains_key(&n) => Type::Enum(n),
                Type::TypeParam(_) if own_args.is_empty() && other_args.is_none() => Type::I64,
                t => t,
            };
            if contract
                && matches!(&ty, Type::Struct(name) | Type::Generic {name,..} if tuple_arity(name).is_some())
                && self.record_paths(&ty).is_some_and(|paths| {
                    paths
                        .iter()
                        .all(|(_, ty)| ty.is_integer() || *ty == Type::Bool)
                })
            {
                continue;
            }
            if ty.is_float() || !self.is_comparable_payload(&ty) {
                return Some((
                    format!("payload of type `{}` cannot be compared", ty.display()),
                    "use `match` and compare the payload itself",
                ));
            }
        }
        None
    }

    pub(crate) fn reassigned_enum_params(&self, sig: &FnDecl, type_args: &[Type]) -> Vec<usize> {
        let summary = self
            .view
            .program
            .summaries
            .by_key
            .get(&crate::cap::fn_canonical_key(sig));
        sig.params
            .iter()
            .enumerate()
            .filter(|(i, p)| {
                let ty = match &p.ty {
                    Type::TypeParam(name) => sig
                        .type_params
                        .iter()
                        .position(|t| t == name)
                        .and_then(|at| type_args.get(at))
                        .unwrap_or(&p.ty),
                    ty => ty,
                };
                matches!(p.ownership, Ownership::Copy)
                    && !self.copies_aggregate(p.ownership, ty)
                    && self.is_payload_enum_ty(ty)
                    && summary.is_none_or(|s| s.mutates_params.contains(i))
            })
            .map(|(i, _)| i)
            .collect()
    }

    pub(crate) fn opaque_value(&self) -> LinExpr {
        self.opaque_counter.set(self.opaque_counter.get() + 1);
        LinExpr::var(format!("?payload{}", self.opaque_counter.get()))
    }

    pub(crate) fn enum_equality(
        &self,
        a: (LinExpr, PayloadValue),
        b: (LinExpr, PayloadValue),
    ) -> (Formula, Formula) {
        let tags = Formula::eq(a.0, b.0);
        let payloads = match (a.1, b.1) {
            (PayloadValue::Unused, PayloadValue::Unused) => None,
            (PayloadValue::Bool(y, n), PayloadValue::Bool(oy, on)) => Some(Formula::Or(vec![
                Formula::And(vec![y, oy]),
                Formula::And(vec![n, on]),
            ])),
            (PayloadValue::Bool(y, n), PayloadValue::Int(p))
            | (PayloadValue::Int(p), PayloadValue::Bool(y, n)) => Some(Formula::Or(vec![
                Formula::And(vec![Formula::eq(p.clone(), LinExpr::constant(1)), y]),
                Formula::And(vec![Formula::eq(p, LinExpr::constant(0)), n]),
            ])),
            (x, y) => {
                let value = |v| match v {
                    PayloadValue::Int(p) => p,
                    _ => self.opaque_value(),
                };
                Some(Formula::eq(value(x), value(y)))
            }
        };
        let yes = match payloads {
            Some(p) => Formula::And(vec![tags, p]),
            None => tags,
        };
        (yes.clone(), Formula::negation(yes))
    }

    fn static_type_of(&self, e: &Expr, st: &VerifyState) -> Option<Type> {
        match &e.kind {
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => {
                field_path(e).and_then(|k| self.resolve_ssa_key_type(st, &k))
            }
            ExprKind::Call { callee, .. } => self
                .view
                .sig_named(&st.crate_name, callee)
                .map(|s| s.ret_ty.clone()),
            _ => None,
        }
    }

    fn pattern_value(
        &self,
        inner: &VerifyState,
        scoped: &HashMap<String, LinExpr>,
        ty: &Type,
        token: Option<LinExpr>,
        literal: Option<&Expr>,
    ) -> Option<PatternValue> {
        if !self.is_comparable_payload(ty) {
            return None;
        }
        Some(match literal {
            Some(arg) if ty.is_float() => {
                PatternValue::Float(self.float_value(arg, inner, scoped)?)
            }
            Some(arg) if *ty == Type::Bool => {
                PatternValue::Bool(self.bool_meaning_of(arg, inner, scoped)?.into())
            }
            Some(arg) => PatternValue::Linear(self.expr_to_lin(arg, inner, scoped)?),
            None => PatternValue::Linear(token.unwrap_or_else(|| self.opaque_value())),
        })
    }

    fn bind_predicate_payload(
        &self,
        inner: &mut VerifyState,
        scoped: &mut HashMap<String, LinExpr>,
        binding: &str,
        ty: Type,
        payload: PatternValue,
    ) -> Option<()> {
        let assume_range = !matches!(payload, PatternValue::Float(_));
        let value = match payload {
            PatternValue::Float(float) => inner.float_input(binding, &ty, &float)?,
            PatternValue::Bool(meaning) => {
                let value = self.opaque_value();
                inner
                    .bool_defs
                    .insert(single_var(&value)?.to_owned(), meaning);
                value
            }
            PatternValue::Linear(value) => value,
        };
        if let Some(ssa) = single_var(&value) {
            if assume_range {
                self.assume_range_for_type(inner, &ty, ssa);
            }
            inner.bind_ssa(binding.to_owned(), ssa.to_owned());
        }
        inner.var_types.insert(binding.to_owned(), ty);
        scoped.insert(binding.to_owned(), value);
        scoped.insert(format!("$binder:{binding}"), LinExpr::constant(1));
        Some(())
    }

    fn bind_pattern(
        &self,
        inner: &mut VerifyState,
        scoped: &mut HashMap<String, LinExpr>,
        (binding, prefix): (&str, &[Stmt]),
        ty: Type,
        token: Option<LinExpr>,
        literal: Option<&Expr>,
    ) -> Option<()> {
        let (binding, prefix) = match prefix {
            [Stmt {
                kind:
                    StmtKind::Let {
                        name,
                        ownership: Ownership::Copy | Ownership::View,
                        refinement: None,
                        value:
                            Expr {
                                kind: ExprKind::Var(source),
                                ..
                            },
                        ..
                    },
                ..
            }] if binding.starts_with("__pattern_payload_") && source == binding => {
                (name.as_str(), &[][..])
            }
            _ => (binding, prefix),
        };
        if self.record_type(&ty) {
            let mut fields = Vec::new();
            for (path, field_ty) in self.record_paths(&ty)? {
                if !field_ty.is_integer() && field_ty != Type::Bool {
                    return None;
                }
                let mut value = literal;
                for part in path.split('.') {
                    let Some(expr) = value else { break };
                    let ExprKind::StructLit { fields, .. } = &expr.kind else {
                        return None;
                    };
                    value = Some(&fields.iter().find(|(key, _)| key == part)?.1);
                }
                let projection = token.as_ref().map(|t| self.projection(t, &path));
                let v = self.pattern_value(inner, scoped, &field_ty, projection, value)?;
                fields.push((format!("{binding}.{path}"), field_ty, v));
            }
            inner.var_types.insert(binding.to_owned(), ty);
            scoped.insert(format!("$binder:{binding}"), LinExpr::constant(1));
            for (name, ty, v) in fields {
                self.bind_predicate_payload(inner, scoped, &name, ty, v)?;
            }
            return self.pattern_bindings(prefix, inner, scoped);
        }
        if prefix.is_empty() && self.is_payload_enum_ty(&ty) {
            let token = match literal {
                Some(arg) => self.stored_enum(arg, inner, scoped)?,
                None => token.unwrap_or_else(|| self.opaque_value()),
            };
            let (tag, payload) = self.token_parts(&token)?;
            scoped.insert(format!("$payload:{binding}"), payload);
            return self.bind_predicate_payload(
                inner,
                scoped,
                binding,
                ty,
                PatternValue::Linear(tag),
            );
        }
        if prefix.is_empty() {
            let value = self.pattern_value(inner, scoped, &ty, token, literal)?;
            return self.bind_predicate_payload(inner, scoped, binding, ty, value);
        }
        None
    }

    pub(crate) fn payload_predicate(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<(Formula, Formula)> {
        let cases = self.match_cases(e, st, subst, |body, inner, scoped| {
            self.scoped_formula(body, inner, scoped)
        })?;
        let yes = Formula::Or(
            cases
                .into_iter()
                .map(|(guard, holds)| Formula::And(vec![guard, holds]))
                .collect(),
        );
        Some((yes.clone(), Formula::negation(yes)))
    }

    pub(crate) fn match_value(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<LinExpr> {
        self.typed_match_value(e, st, subst, &Type::Infer)
    }

    pub(crate) fn typed_match_value(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        ty: &Type,
    ) -> Option<LinExpr> {
        let mut cases = self.match_cases(e, st, subst, |body, inner, scoped| {
            if matches!(body.kind, ExprKind::MatchExpr { .. }) {
                return self.typed_match_value(body, inner, scoped, ty);
            }
            let value = self.contract_measure_on(body, inner, scoped)?;
            if let Some(id) = single_var(&value) {
                if let Some((a, b, _)) = inner.mul_terms.iter().find(|(_, _, name)| name == id) {
                    let bounds = |x| crate::interval::extract_lin_bounds(&inner.path_conds, x);
                    if let Some((lo, hi)) = bounds(a)
                        .zip(bounds(b))
                        .and_then(|(a, b)| word_verify_logic::integer::product_range(a, b))
                    {
                        inner
                            .path_conds
                            .push(Formula::ge(value.clone(), LinExpr::constant(lo)));
                        inner
                            .path_conds
                            .push(Formula::le(value.clone(), LinExpr::constant(hi)));
                    }
                }
            }
            self.checked_proof_arguments(body, inner, scoped)?;
            (*ty == Type::Infer || self.in_type_range(inner, &value, ty)).then_some(value)
        })?;
        let (_, last) = cases.pop()?;
        Some(cases.into_iter().rev().fold(last, |other, (guard, value)| {
            self.choose_value(guard, value, other)
        }))
    }

    fn pattern_bindings(
        &self,
        mut prefix: &[Stmt],
        inner: &mut VerifyState,
        scoped: &mut HashMap<String, LinExpr>,
    ) -> Option<()> {
        if let Some(Stmt {
            kind:
                StmtKind::Let {
                    name,
                    value,
                    refinement: None,
                    ownership: Ownership::Copy,
                    ..
                },
            ..
        }) = prefix.first()
        {
            if name.starts_with("__pattern_subject_") {
                let ExprKind::StructLit {
                    name: root,
                    type_args,
                    ..
                } = &value.kind
                else {
                    return None;
                };
                let ty = if type_args.is_empty() {
                    Type::Struct(root.clone())
                } else {
                    Type::Generic {
                        name: root.clone(),
                        args: type_args.clone(),
                    }
                };
                self.checked_proof_arguments(value, inner, scoped)?;
                self.bind_pattern(inner, scoped, (name, &[]), ty, None, Some(value))?;
                prefix = &prefix[1..];
            }
        }
        for stmt in prefix {
            let StmtKind::Let {
                name,
                value,
                ownership: Ownership::Copy | Ownership::View,
                refinement: None,
                ..
            } = &stmt.kind
            else {
                return None;
            };
            let ty = self.static_type_of(value, inner)?;
            if self.record_type(&ty) {
                let source = field_path(value)?;
                let mut fields = Vec::new();
                for (path, field_ty) in self.record_paths(&ty)? {
                    let key = format!("{source}.{path}");
                    let v = scoped.get(&key).cloned().or_else(|| {
                        (!scoped.contains_key(crate::content::ENTRY_ONLY))
                            .then(|| LinExpr::var(inner.current_ssa(&key)))
                    })?;
                    fields.push((format!("{name}.{path}"), field_ty, v));
                }
                inner.var_types.insert(name.clone(), ty);
                scoped.insert(format!("$binder:{name}"), LinExpr::constant(1));
                for (key, ty, v) in fields {
                    self.bind_predicate_payload(inner, scoped, &key, ty, PatternValue::Linear(v))?;
                }
            } else {
                let payload = self.pattern_value(inner, scoped, &ty, None, Some(value))?;
                self.bind_predicate_payload(inner, scoped, name, ty, payload)?;
            }
        }
        Some(())
    }

    fn scalar_cases<T>(
        &self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        translate: impl Fn(&Expr, &mut VerifyState, &HashMap<String, LinExpr>) -> Option<T>,
    ) -> Option<Vec<(Formula, T)>> {
        self.proof_arithmetic(scrutinee, st, subst)?;
        if let [arm] = arms {
            let (tail, prefix) = arm.body.split_last()?;
            if !prefix.is_empty()
                && matches!(scrutinee.kind, ExprKind::Bool(true))
                && arm.pattern.is_none()
                && arm.binding.is_none()
                && !arm.inout
            {
                let StmtKind::Expr(body) = &tail.kind else {
                    return None;
                };
                let mut inner = st.clone();
                let mut scoped = subst.clone();
                self.pattern_bindings(prefix, &mut inner, &mut scoped)?;
                let holds = translate(body, &mut inner, &scoped)?;
                self.request_payload_terms(st, &inner);
                return Some(vec![(Formula::True, holds)]);
            }
        }
        let boolean = self.is_bool_expr(scrutinee, st, subst);
        let tag = if boolean {
            None
        } else {
            Some(self.expr_to_lin(scrutinee, st, subst)?)
        };
        let mut guards = Vec::new();
        let mut seen = BTreeSet::new();
        let mut complete = false;
        let mut cases = Vec::new();
        for arm in arms {
            let [Stmt {
                kind: StmtKind::Expr(body),
                ..
            }] = arm.body.as_slice()
            else {
                return None;
            };
            if complete || arm.inout || arm.binding.is_some() {
                return None;
            }
            let guard = match &arm.pattern {
                Some(pat) => {
                    let (n, guard) = if let Some(tag) = &tag {
                        let n = pat.pattern_integer()?;
                        (n, Formula::eq(tag.clone(), LinExpr::constant(n)))
                    } else {
                        let ExprKind::Bool(b) = pat.kind else {
                            return None;
                        };
                        let (yes, no) = self.bool_meaning_of(scrutinee, st, subst)?;
                        (i128::from(b), if b { yes } else { no })
                    };
                    if !seen.insert(n) {
                        return None;
                    }
                    complete = boolean && seen.len() == 2;
                    guards.push(guard.clone());
                    guard
                }
                None => {
                    complete = true;
                    Formula::negation(Formula::Or(std::mem::take(&mut guards)))
                }
            };
            let mut inner = st.clone();
            inner.path_conds.push(guard.clone());
            cases.push((guard, translate(body, &mut inner, subst)?));
            self.request_payload_terms(st, &inner);
        }
        complete.then_some(cases)
    }

    fn match_cases<T>(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        translate: impl Fn(&Expr, &mut VerifyState, &HashMap<String, LinExpr>) -> Option<T>,
    ) -> Option<Vec<(Formula, T)>> {
        let ExprKind::MatchExpr { scrutinee, arms } = &e.kind else {
            return None;
        };
        let ty = self.static_type_of(scrutinee, st);
        if ty
            .as_ref()
            .is_none_or(|t| t.is_integer() || *t == Type::Bool)
            && !matches!(scrutinee.kind, ExprKind::EnumVariant { .. })
        {
            return self.scalar_cases(scrutinee, arms, st, subst, translate);
        }
        let (name, args, literal) = match &scrutinee.kind {
            ExprKind::EnumVariant {
                enum_name,
                type_args,
                payload,
                ..
            } => {
                self.proof_arithmetic(scrutinee, st, subst)?;
                (enum_name.as_str(), type_args.as_slice(), payload.as_deref())
            }
            ExprKind::Var(_) | ExprKind::FieldAccess(..) => {
                let (name, args) = enum_name_of(ty.as_ref()?)?;
                (name, args, None)
            }
            _ => return None,
        };
        let variants = self.enums.get(name)?;
        let mut remaining: BTreeSet<_> = variants.values().map(|v| v.discriminant).collect();
        if remaining.is_empty() || remaining.len() != variants.len() {
            return None;
        }
        let tag = self.expr_to_lin(scrutinee, st, subst)?;
        let constant_tag = tag.as_const();
        let selected = |disc: i64| Formula::eq(tag.clone(), LinExpr::constant(disc.into()));
        let mut cases = Vec::with_capacity(arms.len());
        for arm in arms {
            let (tail, prefix) = arm.body.split_last()?;
            let StmtKind::Expr(body) = &tail.kind else {
                return None;
            };
            if arm.inout || remaining.is_empty() {
                return None;
            }
            let (guard, variant) = match arm.pattern.as_ref().map(|p| &p.kind) {
                Some(ExprKind::EnumVariant {
                    enum_name,
                    variant,
                    payload: None,
                    type_args,
                }) if (enum_name.is_empty() || enum_name == name)
                    && (type_args.is_empty() || type_args == args) =>
                {
                    let decl = variants.get(variant)?;
                    if !remaining.remove(&decl.discriminant) {
                        return None;
                    }
                    if constant_tag.is_some_and(|disc| disc != i128::from(decl.discriminant)) {
                        continue;
                    }
                    (selected(decl.discriminant), Some(decl))
                }
                None if constant_tag.is_some() && !cases.is_empty() => {
                    remaining.clear();
                    continue;
                }
                None => (
                    Formula::Or(
                        std::mem::take(&mut remaining)
                            .into_iter()
                            .map(selected)
                            .collect(),
                    ),
                    None,
                ),
                _ => return None,
            };
            let mut inner = st.clone();
            let mut scoped = subst.clone();
            inner.path_conds.push(guard.clone());
            if let Some(binding) = &arm.binding {
                let variant = variant?;
                let ty =
                    self.subst_enum_payload(&st.crate_name, name, args, variant.payload.as_ref()?);
                let token = field_path(scrutinee)
                    .and_then(|key| subst.get(&format!("$payload:{key}")).cloned())
                    .or_else(|| payload_var(&tag));
                self.bind_pattern(
                    &mut inner,
                    &mut scoped,
                    (binding, prefix),
                    ty,
                    token,
                    literal,
                )?;
            } else if !prefix.is_empty() {
                return None;
            }
            let holds = translate(body, &mut inner, &scoped)?;
            self.request_payload_terms(st, &inner);
            cases.push((guard, holds));
        }
        remaining.is_empty().then_some(cases)
    }

    pub(crate) fn enum_comparison_meaning(
        &self,
        op: BinOp,
        l: &Expr,
        r: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Option<(Formula, Formula)>> {
        let constructor = |e: &Expr| {
            let ExprKind::Call { callee, args, .. } = &e.kind else {
                return None;
            };
            let sig = self.view.sig_named(&st.crate_name, callee)?;
            if !self.is_payload_enum_ty(&sig.ret_ty) {
                return None;
            }
            self.definition_of(st, subst, callee, args, 0)
                .filter(|x| self.payload_enum_ctor(x).is_some())
        };
        let (left, right) = (constructor(l), constructor(r));
        self.enum_relation(
            op,
            left.as_ref().unwrap_or(l),
            right.as_ref().unwrap_or(r),
            st,
            subst,
            false,
        )
    }

    pub(crate) fn enum_identity(
        &self,
        l: &Expr,
        r: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Option<(Formula, Formula)>> {
        self.enum_relation(BinOp::Eq, l, r, st, subst, true)
    }

    fn payload_type(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Type> {
        self.content_type(e, st, subst)
            .or_else(|| {
                let path = field_path(e)?;
                self.resolve_ssa_key_type(st, crate::old::old_path(&path).unwrap_or(&path))
            })
            .filter(|t| self.is_payload_enum_ty(t))
    }

    pub(crate) fn stored_enum(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<LinExpr> {
        let tag = self.expr_to_lin(e, st, subst)?;
        let value = match self.payload_enum_ctor(e) {
            Some((_, _, Some(arg), _)) if !matches!(arg.kind, ExprKind::Unit) => {
                self.model_value(arg, st, subst, None)?
            }
            Some(_) => LinExpr::constant(0),
            None => payload_var(&tag).unwrap_or_else(|| self.opaque_value()),
        };
        Some(self.enum_token(tag, value))
    }

    fn enum_token(&self, tag: LinExpr, value: LinExpr) -> LinExpr {
        let id = self.theory.borrow_mut().vector(vec![tag, value]);
        LinExpr::var(format!("$enum:{id}"))
    }

    pub(crate) fn observe_enum_value(&self, st: &mut VerifyState, tag: &LinExpr) -> LinExpr {
        let value = payload_var(tag).unwrap_or_else(|| self.opaque_value());
        let token = self.enum_token(tag.clone(), value.clone());
        for (projection, field) in [("$enum_tag", tag.clone()), ("$enum_payload", value)] {
            let selected = self.select(projection, token.clone());
            st.path_conds.push(Formula::eq(selected, field));
        }
        token
    }

    fn enum_parts(
        &self,
        e: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<(LinExpr, LinExpr)> {
        if let Some(token) = self.content_lin(e, st, subst) {
            return self.token_parts(&token);
        }
        let tag = self.expr_to_lin(e, st, subst)?;
        let value = payload_var(&tag).unwrap_or_else(|| self.opaque_value());
        Some((tag, value))
    }

    fn token_parts(&self, token: &LinExpr) -> Option<(LinExpr, LinExpr)> {
        if let Some(id) = single_var(token).and_then(|key| key.strip_prefix("$enum:")) {
            let theory = self.theory.borrow();
            let [tag, value] = theory.vector_values(id)? else {
                return None;
            };
            return Some((tag.clone(), value.clone()));
        }
        Some((
            self.select("$enum_tag", token.clone()),
            self.select("$enum_payload", token.clone()),
        ))
    }

    pub(crate) fn enum_key(
        &self,
        ty: &Type,
        l: &Expr,
        r: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        self.storage_identity(
            st,
            ty,
            self.enum_parts(l, st, subst)?,
            self.enum_parts(r, st, subst)?,
            true,
            &mut 128,
        )
    }

    fn storage_identity(
        &self,
        st: &VerifyState,
        ty: &Type,
        (a, x): (LinExpr, LinExpr),
        (b, y): (LinExpr, LinExpr),
        key: bool,
        budget: &mut usize,
    ) -> Option<Formula> {
        *budget = budget.checked_sub(1)?;
        let (name, args) = enum_name_of(ty)?;
        let mut active = Vec::new();
        for variant in self.enums.get(name)?.values() {
            let chosen = || {
                let tag = LinExpr::constant(variant.discriminant.into());
                Formula::And(vec![
                    Formula::eq(a.clone(), tag.clone()),
                    Formula::eq(b.clone(), tag),
                ])
            };
            let Some(raw) = &variant.payload else {
                active.push(chosen());
                continue;
            };
            let inner = self.subst_enum_payload(&st.crate_name, name, args, raw);
            let tokens = || Formula::eq(x.clone(), y.clone());
            let equal = if inner == Type::Unit {
                Formula::True
            } else if self.is_payload_enum_ty(&inner) {
                let nested = self.storage_identity(
                    st,
                    &inner,
                    self.token_parts(&x)?,
                    self.token_parts(&y)?,
                    key,
                    budget,
                )?;
                Formula::Or(vec![tokens(), nested])
            } else if self.record_type(&inner) {
                self.payload_record_identity(st, &inner, &x, &y, key)
                    .unwrap_or_else(tokens)
            } else {
                tokens()
            };
            active.push(Formula::And(vec![chosen(), equal]));
        }
        Some(Formula::Or(active))
    }

    pub(crate) fn inline_tuple_match(&self, f: &FnDecl) -> Option<FnDecl> {
        let (binding, branch) = match f.body.as_slice() {
            [Stmt {
                kind:
                    StmtKind::Let {
                        name,
                        value,
                        refinement: None,
                        ..
                    },
                ..
            }, branch, ..] => (Some((name, value)), branch),
            [branch, ..] => (None, branch),
            _ => return None,
        };
        let StmtKind::Match { scrutinee, arms } = &branch.kind else {
            return None;
        };
        let value = match binding {
            Some((name, value)) if matches!(&scrutinee.kind,ExprKind::Var(v) if v==name) => value,
            Some(_) => return None,
            None => scrutinee,
        };
        let ExprKind::Call { callee, args, .. } = &value.kind else {
            return None;
        };
        let sig = self.view.contracts().function(&f.crate_name, callee)?;
        if sig.crate_name != f.crate_name
            || !sig.requires.is_empty()
            || sig.params.len() != args.len()
            || sig
                .params
                .iter()
                .any(|p| p.refinement.is_some() || !p.ty.is_integer())
            || args
                .iter()
                .any(|e| !matches!(e.kind, ExprKind::Var(_)) && e.pattern_integer().is_none())
        {
            return None;
        }
        let body = crate::summary::pure_return(sig)?;
        let (en, variant, Some(payload), type_args) = self.payload_enum_ctor(&body)? else {
            return None;
        };
        let ExprKind::StructLit {
            name: tuple,
            fields,
            ..
        } = &payload.kind
        else {
            return None;
        };
        if tuple_arity(tuple) != Some(fields.len()) {
            return None;
        }
        let arm = selected_arm(arms, en, variant, type_args)?;
        let mut replay = f.clone();
        replay.body.clone_from(&arm.body);
        let Some(binding) = &arm.binding else {
            return Some(replay);
        };
        let mut bound = BTreeSet::new();
        for stmt in replay.body.get_mut(..fields.len())? {
            let StmtKind::Let {
                name,
                value,
                refinement: None,
                ..
            } = &mut stmt.kind
            else {
                return None;
            };
            let ExprKind::FieldAccess(base, key) = &value.kind else {
                return None;
            };
            if !matches!(&base.kind,ExprKind::Var(root) if root==binding) {
                return None;
            }
            let (_, rhs) = fields.iter().find(|(k, _)| k == key)?;
            *value = if let ExprKind::Var(param) = &rhs.kind {
                let i = sig.params.iter().position(|p| p.name == *param)?;
                if matches!(&args[i].kind,ExprKind::Var(v) if bound.contains(v)) {
                    return None;
                }
                args[i].clone()
            } else {
                rhs.pattern_integer()?;
                rhs.clone()
            };
            bound.insert(name.clone());
        }
        Some(replay)
    }

    fn tuple_relation(
        &self,
        l: &Expr,
        r: &Expr,
        fields: &[(String, Expr)],
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Formula> {
        let tag = self.expr_to_lin(l, st, subst)?;
        let mut terms = vec![Formula::eq(tag.clone(), self.expr_to_lin(r, st, subst)?)];
        let literal = match self.payload_enum_ctor(l) {
            Some((
                _,
                _,
                Some(Expr {
                    kind: ExprKind::StructLit { fields, .. },
                    ..
                }),
                _,
            )) => Some(fields),
            Some(_) => return Some(Formula::False),
            None => None,
        };
        for (key, rhs) in fields {
            let lhs = if let Some(values) = literal {
                let (_, expr) = values.iter().find(|(k, _)| k == key)?;
                self.expr_to_lin(expr, st, subst)?
            } else {
                let token = field_path(l)
                    .and_then(|path| subst.get(&format!("$payload:{path}")).cloned())
                    .or_else(|| payload_var(&tag))?;
                self.projection(&token, key)
            };
            terms.push(Formula::eq(lhs, self.expr_to_lin(rhs, st, subst)?));
        }
        Some(Formula::And(terms))
    }

    fn enum_relation(
        &self,
        op: BinOp,
        l: &Expr,
        r: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        storage: bool,
    ) -> Option<Option<(Formula, Formula)>> {
        if !matches!(
            op,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        ) {
            return None;
        }
        let (lc, rc) = (self.payload_enum_ctor(l), self.payload_enum_ctor(r));
        if lc.is_none() && rc.is_none() {
            let ty = self
                .payload_type(l, st, subst)
                .or_else(|| self.payload_type(r, st, subst))?;
            if !storage {
                return Some(None);
            }
            let identity = || {
                let same = self.storage_identity(
                    st,
                    &ty,
                    self.enum_parts(l, st, subst)?,
                    self.enum_parts(r, st, subst)?,
                    false,
                    &mut 128,
                )?;
                Some((same.clone(), Formula::negation(same)))
            };
            return Some(identity());
        }
        if !matches!(op, BinOp::Eq | BinOp::Ne) {
            return Some(None);
        }
        if !storage {
            for (other, ctor, payload) in [(l, r, rc), (r, l, lc)] {
                if let Some((
                    _,
                    _,
                    Some(Expr {
                        kind: ExprKind::StructLit { name, fields, .. },
                        ..
                    }),
                    _,
                )) = payload
                {
                    if tuple_arity(name) == Some(fields.len()) {
                        return Some(self.tuple_relation(other, ctor, fields, st, subst).map(
                            |yes| {
                                let no = Formula::negation(yes.clone());
                                if op == BinOp::Eq {
                                    (yes, no)
                                } else {
                                    (no, yes)
                                }
                            },
                        ));
                    }
                }
            }
        }
        let has_args = [lc, rc].iter().any(
            |c| matches!(c, Some((_, _, Some(arg), _)) if !matches!(arg.kind, ExprKind::Unit)),
        );
        let side = |e: &Expr| -> Option<(LinExpr, PayloadValue)> {
            if self.payload_enum_ctor(e).is_none() && self.content_type(e, st, subst).is_some() {
                let (tag, value) = self.enum_parts(e, st, subst)?;
                return Some((
                    tag,
                    if has_args {
                        PayloadValue::Int(value)
                    } else {
                        PayloadValue::Unused
                    },
                ));
            }
            let tag = self.expr_to_lin(e, st, subst)?;
            if !has_args {
                return Some((tag, PayloadValue::Unused));
            }
            let value = match self.payload_enum_ctor(e) {
                Some((_, _, Some(arg), _)) if storage && self.payload_enum_ctor(arg).is_some() => {
                    PayloadValue::Int(self.stored_enum(arg, st, subst)?)
                }
                Some((_, _, Some(arg), _))
                    if storage
                        && self.static_type_of(arg, st).is_some_and(|ty| {
                            self.record_type(&ty)
                                || self.is_payload_enum_ty(&ty)
                                || matches!(ty, Type::Array(..))
                        }) =>
                {
                    let ty = self.static_type_of(arg, st)?;
                    PayloadValue::Int(self.model_value(arg, st, subst, Some(&ty))?)
                }
                Some((_, _, Some(arg), _)) if self.float_operand(arg, st, subst) => {
                    if !storage {
                        return None;
                    }
                    PayloadValue::Int(self.float_storage(arg, st, subst, None)?)
                }
                Some((_, _, Some(arg), _)) => match self.bool_meaning_of(arg, st, subst) {
                    Some((y, n)) => PayloadValue::Bool(y, n),
                    None => self
                        .expr_to_lin(arg, st, subst)
                        .map_or(PayloadValue::Unknown, PayloadValue::Int),
                },
                Some(_) => PayloadValue::Unknown,
                None => payload_var(&tag).map_or(PayloadValue::Unknown, PayloadValue::Int),
            };
            Some((tag, value))
        };
        let meaning = side(l).zip(side(r)).and_then(|(a, b)| {
            if storage {
                if let (PayloadValue::Int(x), PayloadValue::Int(y)) = (&a.1, &b.1) {
                    let (name, _, _, args) = lc.or(rc)?;
                    let ty = self
                        .payload_type(l, st, subst)
                        .or_else(|| self.payload_type(r, st, subst))
                        .unwrap_or_else(|| Type::Generic {
                            name: name.into(),
                            args: args.into(),
                        });
                    let same = self.storage_identity(
                        st,
                        &ty,
                        (a.0, x.clone()),
                        (b.0, y.clone()),
                        false,
                        &mut 128,
                    )?;
                    return Some((same.clone(), Formula::negation(same)));
                }
            }
            Some(self.enum_equality(a, b))
        });
        Some(meaning.map(|(y, n)| if op == BinOp::Eq { (y, n) } else { (n, y) }))
    }
}

#[cfg(test)]
mod tests;
