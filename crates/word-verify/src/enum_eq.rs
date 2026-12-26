use std::collections::{BTreeSet, HashMap};
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

use crate::state::{single_var, VerifyState};
use crate::summary::field_path;
use crate::Verifier;

pub(crate) const PAYLOAD: &str = "!p";

pub(crate) fn payload_var(value: &LinExpr) -> Option<LinExpr> {
    single_var(value).map(|v| LinExpr::var(format!("{}{}", v, PAYLOAD)))
}

pub(crate) enum PayloadValue {
    Unused,
    Unknown,
    Int(LinExpr),
    Bool(Formula, Formula),
}

fn enum_name_of(ty: &Type) -> Option<(&str, &[Type])> {
    match ty {
        Type::Enum(n) => Some((n, &[])),
        Type::Generic { name, args } => Some((name, args)),
        _ => None,
    }
}

fn var_equality(f: &Formula) -> Option<(&str, &str)> {
    let Formula::And(parts) = f else { return None };
    let [Formula::Le(a), Formula::Le(b)] = parts.as_slice() else {
        return None;
    };
    if a.constant != 0 || b.constant != 0 || a.coeffs.len() != 2 || b.coeffs.len() != 2 {
        return None;
    }
    let mut it = a.coeffs.iter();
    let ((x, cx), (y, cy)) = (it.next()?, it.next()?);
    if (*cx).abs() != 1 || *cx + *cy != 0 {
        return None;
    }
    if b.coeffs.get(x) != Some(&-*cx) || b.coeffs.get(y) != Some(&-*cy) {
        return None;
    }
    Some((x, y))
}

fn scan<'f>(
    f: &'f Formula,
    mentioned: &mut BTreeSet<&'f str>,
    edges: &mut HashMap<&'f str, Vec<&'f str>>,
) {
    if let Some((x, y)) = var_equality(f) {
        edges.entry(x).or_default().push(y);
        edges.entry(y).or_default().push(x);
    }
    match f {
        Formula::Le(e) => {
            mentioned.extend(e.coeffs.keys().filter_map(|k| k.strip_suffix(PAYLOAD)));
        }
        Formula::And(fs) | Formula::Or(fs) => {
            for g in fs {
                scan(g, mentioned, edges);
            }
        }
        Formula::Not(g) => scan(g, mentioned, edges),
        _ => {}
    }
}

fn link(f: &Formula, carriers: &BTreeSet<&str>) -> Formula {
    if let Some((x, y)) = var_equality(f) {
        if carriers.contains(x) {
            let payloads = Formula::eq(
                LinExpr::var(format!("{}{}", x, PAYLOAD)),
                LinExpr::var(format!("{}{}", y, PAYLOAD)),
            );
            return Formula::And(vec![f.clone(), payloads]);
        }
    }
    match f {
        Formula::And(fs) => Formula::And(fs.iter().map(|g| link(g, carriers)).collect()),
        Formula::Or(fs) => Formula::Or(fs.iter().map(|g| link(g, carriers)).collect()),
        Formula::Not(g) => Formula::negation(link(g, carriers)),
        other => other.clone(),
    }
}

pub(crate) fn link_payload_equalities(conds: &[Formula], goal: &Formula) -> Option<Vec<Formula>> {
    let mut mentioned = BTreeSet::new();
    let mut edges = HashMap::new();
    for f in conds.iter().chain(std::iter::once(goal)) {
        scan(f, &mut mentioned, &mut edges);
    }
    if mentioned.is_empty() {
        return None;
    }
    let mut stack: Vec<&str> = mentioned.iter().copied().collect();
    while let Some(v) = stack.pop() {
        for next in edges.get(v).into_iter().flatten() {
            if mentioned.insert(next) {
                stack.push(next);
            }
        }
    }
    Some(conds.iter().map(|f| link(f, &mentioned)).collect())
}

impl<'a> Verifier<'a> {
    pub(crate) fn is_payload_enum(&self, name: &str) -> bool {
        self.enums
            .get(name)
            .is_some_and(|v| v.values().any(|d| d.payload.is_some()))
    }

    pub(crate) fn is_payload_enum_ty(&self, ty: &Type) -> bool {
        enum_name_of(ty).is_some_and(|(n, _)| self.is_payload_enum(n))
    }

    pub(crate) fn is_comparable_payload(&self, ty: &Type) -> bool {
        ty.is_integer()
            || *ty == Type::Bool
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
            if !self.is_comparable_payload(&ty) {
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
                    && self.is_payload_enum_ty(ty)
                    && summary.is_none_or(|s| s.mutates_params.contains(i))
            })
            .map(|(i, _)| i)
            .collect()
    }

    fn opaque_value(&self) -> LinExpr {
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

    pub(crate) fn enum_comparison_meaning(
        &self,
        op: BinOp,
        l: &Expr,
        r: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Option<(Formula, Formula)>> {
        if !matches!(
            op,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        ) {
            return None;
        }
        let (lc, rc) = (self.payload_enum_ctor(l), self.payload_enum_ctor(r));
        if lc.is_none() && rc.is_none() {
            let payload = |e| {
                self.static_type_of(e, st)
                    .is_some_and(|t| self.is_payload_enum_ty(&t))
            };
            return (payload(l) || payload(r)).then_some(None);
        }
        if !matches!(op, BinOp::Eq | BinOp::Ne) {
            return Some(None);
        }
        let has_args = [lc, rc]
            .iter()
            .any(|c| matches!(c, Some((_, _, Some(_), _))));
        let side = |e: &Expr| -> Option<(LinExpr, PayloadValue)> {
            let tag = self.expr_to_lin(e, st, subst)?;
            if !has_args {
                return Some((tag, PayloadValue::Unused));
            }
            let value = match self.payload_enum_ctor(e) {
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
        let meaning = side(l).zip(side(r)).map(|(a, b)| self.enum_equality(a, b));
        Some(meaning.map(|(y, n)| if op == BinOp::Eq { (y, n) } else { (n, y) }))
    }
}
