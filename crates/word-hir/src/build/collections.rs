use super::{call::Goal, proof::ProofType, Builder};
use crate::{typeck, HirExpr, HirTy as Ty};
use word_ast::{Expr, ExprKind, Span, Type};

fn element(ty: &Ty) -> bool {
    (ty.is_scalar() && *ty != Ty::Unit)
        || matches!(ty, Ty::TypeParam(_) | Ty::Struct(..) | Ty::Enum(..))
        || matches!(ty, Ty::Slice(t) if **t == Ty::U8)
}

fn sequence(element: Ty) -> Ty {
    Ty::Seq(Box::new(element))
}

fn map(key: Ty, value: Ty) -> Ty {
    Ty::Map(Box::new(key), Box::new(value))
}

pub(super) fn open_empty(mut expr: &Expr) -> bool {
    while let ExprKind::Call { callee, args, .. } = &expr.kind {
        match (callee.as_str(), args.as_slice()) {
            ("seq_empty" | "map_empty", []) => return true,
            ("seq_pop" | "seq_swap" | "map_del", [base, ..]) => expr = base,
            _ => break,
        }
    }
    false
}

impl Builder<'_, '_> {
    pub(super) fn check_ghost_type(&mut self, ty: &Ty, span: Span) {
        self.check_spec_type(ty, span, &[]);
    }

    pub(super) fn check_spec_type(&mut self, ty: &Ty, span: Span, instance_args: &[Type]) {
        let valid_element = |t: &Ty| match self.env.proof_type(t) {
            ProofType::Value => element(t),
            ProofType::Identity => {
                (element(t) || matches!(t, Ty::Resource { .. }))
                    && instance_args
                        .iter()
                        .any(|arg| self.env.resolve(arg, self.crate_name, &[]).as_ref() == Ok(t))
            }
            ProofType::Invalid => false,
        };
        let valid = match ty {
            Ty::Seq(t) => valid_element(t),
            Ty::Map(k, v) => valid_element(k) && valid_element(v),
            _ => element(ty) && self.env.proof_value(ty),
        };
        if !valid {
            let borrowed = |t: &Ty| matches!(t, Ty::Slice(_)) && !valid_element(t);
            let message = match ty {
                Ty::Seq(t) if borrowed(t) => "borrowed Slice<T> cannot be stored in a Vec<T> or Seq ghost model. Use owned elements or an index/range wrapper".into(),
                Ty::Map(k, v) if borrowed(k) || borrowed(v) => "borrowed Slice<T> cannot be stored in a Map ghost model. Use owned keys and values or an index/range wrapper".into(),
                _ => format!("invalid ghost type {ty:?}"),
            };
            self.error("E_PROOF_TYPE", span, message);
        }
    }

    fn collection_model(&self, ty: &Ty) -> Option<&crate::hir::HirModel> {
        let Ty::Struct(id, args) = ty else {
            return None;
        };
        let decl = self.env.struct_of(*id)?;
        if args.len() != decl.type_params.len() {
            return None;
        }
        let mut models = decl
            .models
            .iter()
            .filter(|m| matches!(m.ty, Ty::Seq(_) | Ty::Map(..)));
        let model = models.next()?;
        if models.next().is_some() {
            return None;
        }
        Some(model)
    }

    pub(super) fn require_key(&mut self, key: &HirExpr, expected: &Ty) {
        if let Ty::Slice(elem) = &key.ty {
            if self.collection_model(expected).is_some_and(|model| {
                model.is_key
                    && !model.is_ghost
                    && self.env.proof_value(expected)
                    && matches!(self.env.field_ty(expected, &model.name), Some(Ty::Seq(t)) if t == *elem)
            }) {
                return;
            }
        }
        self.require_type(key, expected);
    }

    pub(super) fn collection_types(&self, ty: &Ty, name: &str) -> Option<(Ty, Ty)> {
        let model = self.collection_model(ty)?;
        let ty = self.env.field_ty(ty, &model.name)?;
        match (name, ty) {
            ("vec_at", Ty::Seq(t)) if element(&t) => Some((Ty::I64, *t)),
            ("map_has" | "map_value", Ty::Map(k, v)) if element(&k) && element(&v) => {
                Some((*k, *v))
            }
            _ => None,
        }
    }

    fn projection_element(&self, ty: &Ty) -> Option<Ty> {
        match ty {
            Ty::Slice(t) | Ty::Array(t, _) if element(t) => Some((**t).clone()),
            _ => self.collection_types(ty, "vec_at").map(|(_, t)| t),
        }
    }

    fn permutation_element(&self, ty: &Ty) -> Option<Ty> {
        match ty {
            Ty::Seq(t) => Some((**t).clone()),
            _ => self.projection_element(ty),
        }
    }

    fn checked_argument(&mut self, arg: &Expr, ty: &Ty) -> HirExpr {
        let value = self.expr(arg, Some(ty));
        self.require_type(&value, ty);
        value
    }

    pub(super) fn spec_collection(
        &mut self,
        goal: Goal<'_>,
        name: &str,
        args: &[&Expr],
    ) -> (Vec<HirExpr>, Ty) {
        let invalid = |builder: &mut Self| {
            builder.error(
                "E_PROOF_TYPE",
                goal.span,
                format!("invalid arguments to {name}"),
            );
            typeck::unknown(name)
        };
        match (name, args) {
            ("seq_empty" | "map_empty", []) => {
                let ty = match (name, goal.want) {
                    ("seq_empty", Some(t @ Ty::Seq(_))) | ("map_empty", Some(t @ Ty::Map(..))) => {
                        t.clone()
                    }
                    ("seq_empty", _) => sequence(Ty::I64),
                    _ => map(Ty::I64, Ty::I64),
                };
                self.check_ghost_type(&ty, goal.span);
                (vec![], ty)
            }
            ("key_determined", [a, b]) => {
                let left = self.expr(a, None);
                let right = self.expr(b, None);
                (vec![left, right], Ty::Bool)
            }
            ("same_value" | "same_key", [a, b]) => {
                let left = self.expr(a, None);
                let right = self.checked_argument(b, &left.ty);
                (vec![left, right], Ty::Bool)
            }
            ("perm", [a, b]) => {
                let reverse = open_empty(a);
                let (first, second) = if reverse { (b, a) } else { (a, b) };
                let first = self.expr(first, None);
                let elem = self.permutation_element(&first.ty);
                let hint = elem.clone().map(sequence);
                let second = self.expr(second, hint.as_ref());
                if elem.is_none() || elem != self.permutation_element(&second.ty) {
                    invalid(self);
                }
                let values = if reverse {
                    vec![second, first]
                } else {
                    vec![first, second]
                };
                (values, Ty::Bool)
            }
            ("seq_view", [base] | [base, _]) => {
                let source = self.expr(base, None);
                let ty = self
                    .projection_element(&source.ty)
                    .map(sequence)
                    .unwrap_or_else(|| invalid(self));
                let mut values = vec![source];
                if let [_, n] = args {
                    values.push(self.checked_argument(n, &Ty::I64));
                }
                (values, ty)
            }
            ("seq_len" | "seq_pop", [base])
            | ("seq_get" | "seq_push", [base, _])
            | ("seq_set" | "seq_swap", [base, _, _]) => {
                let mut item = None;
                let hint = match (name, goal.want) {
                    ("seq_get", Some(t)) if element(t) => Some(sequence(t.clone())),
                    (_, Some(ty @ Ty::Seq(_))) => Some(ty.clone()),
                    ("seq_push" | "seq_set", _) if open_empty(base) => {
                        let value = self.expr(args.last().unwrap(), None);
                        let hint = sequence(value.ty.clone());
                        item = Some(value);
                        Some(hint)
                    }
                    _ => None,
                };
                let source = self.expr(base, hint.as_ref());
                let elem = match &source.ty {
                    Ty::Seq(t) => (**t).clone(),
                    _ => invalid(self),
                };
                let ty = match name {
                    "seq_len" => Ty::I64,
                    "seq_get" => elem.clone(),
                    _ => source.ty.clone(),
                };
                let mut values = vec![source];
                for (i, arg) in args.iter().enumerate().skip(1) {
                    if name == "seq_push" || name == "seq_set" && i == 2 {
                        let value = item.take().unwrap_or_else(|| self.expr(arg, Some(&elem)));
                        self.require_type(&value, &elem);
                        values.push(value);
                    } else {
                        values.push(self.checked_argument(arg, &Ty::I64));
                    }
                }
                (values, ty)
            }
            ("map_len_spec", [base]) => {
                let source = self.expr(base, None);
                if !matches!(source.ty, Ty::Map(..)) {
                    invalid(self);
                }
                (vec![source], Ty::I64)
            }
            ("map_has" | "map_get" | "map_del", [base, key])
            | ("map_put" | "map_put_if_absent" | "map_update_at", [base, key, _]) => {
                let mut entry = None;
                let projected = match goal.want {
                    Some(Ty::Map(k, v)) if typeck::is_unknown(k) => Some(v.as_ref()),
                    Some(t) if name == "map_get" && element(t) => Some(t),
                    _ => None,
                };
                let hint = match goal.want {
                    Some(ty @ Ty::Map(..)) if projected.is_none() => Some(ty.clone()),
                    _ if open_empty(base) => {
                        let key = self.expr(key, None);
                        let value = args.get(2).map(|v| self.expr(v, projected));
                        let result = value
                            .as_ref()
                            .map(|v| v.ty.clone())
                            .or_else(|| projected.cloned())
                            .unwrap_or(Ty::I64);
                        let hint = map(key.ty.clone(), result);
                        entry = Some((key, value));
                        Some(hint)
                    }
                    _ if matches!(&base.kind, ExprKind::Call { callee, .. } if matches!(callee.as_str(), "map_put" | "map_put_if_absent" | "map_update_at" | "map_del")) => {
                        projected.map(|v| map(typeck::unknown("map key"), v.clone()))
                    }
                    _ => None,
                };
                let source = self.expr(base, hint.as_ref());
                let (key_ty, value_ty) = match &source.ty {
                    Ty::Map(k, v) => ((**k).clone(), (**v).clone()),
                    ty if name == "map_has" => self
                        .collection_types(ty, name)
                        .unwrap_or_else(|| (invalid(self), Ty::Bool)),
                    _ => (invalid(self), typeck::unknown(name)),
                };
                let ty = match name {
                    "map_has" => Ty::Bool,
                    "map_get" => value_ty.clone(),
                    _ => source.ty.clone(),
                };
                let (key, value) = entry.unwrap_or_else(|| {
                    (
                        self.expr(key, Some(&key_ty)),
                        args.get(2).map(|v| self.expr(v, Some(&value_ty))),
                    )
                });
                if value.is_some() {
                    self.require_type(&key, &key_ty);
                } else {
                    self.require_key(&key, &key_ty);
                }
                let mut values = vec![source, key];
                if let Some(value) = value {
                    self.require_type(&value, &value_ty);
                    values.push(value);
                }
                (values, ty)
            }
            _ => (
                args.iter().map(|a| self.expr(a, None)).collect(),
                invalid(self),
            ),
        }
    }
}
