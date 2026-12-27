use super::{call::Goal, Builder};
use crate::{typeck, HirExpr, HirTy as Ty};
use word_ast::{Expr, ExprKind, Span, Type};

fn scalar(ty: &Ty) -> bool {
    (ty.is_scalar() && *ty != Ty::Unit) || matches!(ty, Ty::TypeParam(_))
}

fn sequence(element: Ty) -> Ty {
    Ty::Seq(Box::new(element))
}

fn map(key: Ty, value: Ty) -> Ty {
    Ty::Map(Box::new(key), Box::new(value))
}

fn open_empty(mut expr: &Expr) -> bool {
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
    pub(super) fn ghost_type(&mut self, ty: &Type, span: Span) -> Ty {
        let result = match ty {
            Type::Generic { name, args } => match (name.as_str(), args.as_slice()) {
                ("Seq", [t]) => sequence(self.ty(t, span)),
                ("Map", [k, v]) => map(self.ty(k, span), self.ty(v, span)),
                _ => typeck::unknown(ty.display()),
            },
            _ => self.ty(ty, span),
        };
        self.check_ghost_type(&result, span);
        result
    }

    fn check_ghost_type(&mut self, ty: &Ty, span: Span) {
        let valid = match ty {
            Ty::Seq(t) => scalar(t),
            Ty::Map(k, v) => scalar(k) && scalar(v),
            _ => scalar(ty),
        };
        if !valid {
            self.error(
                "E_PROOF_TYPE",
                span,
                format!("expected a scalar, Seq<T> or Map<K,V> of scalars, found {ty:?}"),
            );
        }
    }

    fn projection_element(&self, ty: &Ty) -> Option<Ty> {
        match ty {
            Ty::Slice(t) | Ty::Array(t, _) if scalar(t) => Some((**t).clone()),
            Ty::Struct(id, args) if self.env.defs.get(*id).crate_name == "std-alloc" => {
                let definition = self.env.defs.get(*id);
                let decl =
                    self.env.program.structs.iter().find(|s| {
                        s.name == definition.name && s.crate_name == definition.crate_name
                    })?;
                let origin = decl.mono_origin.as_ref().unwrap_or(&decl.name);
                if !decl.is_opaque || !matches!(origin.as_str(), "RawBuf" | "std_alloc__RawBuf") {
                    return None;
                }
                match args.as_slice() {
                    [t] if scalar(t) => Some(t.clone()),
                    [] => {
                        let suffix = decl.name.strip_prefix(origin)?.strip_prefix("__")?;
                        let item = match suffix {
                            "i64" => Type::I64,
                            "u8" => Type::U8,
                            "bool" => Type::Bool,
                            _ => Type::from_contextual_numeric(suffix)?,
                        };
                        self.env.resolve(&item, &definition.crate_name, &[]).ok()
                    }
                    _ => None,
                }
            }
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
                    ("seq_get", Some(t)) if scalar(t) => Some(sequence(t.clone())),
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
            ("map_has" | "map_get" | "map_del", [base, key]) | ("map_put", [base, key, _]) => {
                let mut entry = None;
                let projected = match goal.want {
                    Some(Ty::Map(k, v)) if typeck::is_unknown(k) => Some(v.as_ref()),
                    Some(t) if name == "map_get" && scalar(t) => Some(t),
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
                    _ if matches!(&base.kind, ExprKind::Call { callee, .. } if matches!(callee.as_str(), "map_put" | "map_del")) => {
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
                self.require_type(&key, &key_ty);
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
