use crate::float_order::{compare, FloatValue};
use crate::state::{single_var, ExprInfo, VerifyState};
use crate::summary::field_path;
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};
use word_verify_logic::float::Width;

type Fields = Vec<(String, Type)>;

enum Value {
    Scalar(LinExpr),
    Float(FloatValue),
}

impl VerifyState {
    fn equality_value(&self, ty: &Type, value: LinExpr) -> Option<Value> {
        if ty.is_float() {
            Some(Value::Float(self.floats.get(single_var(&value)?)?.clone()))
        } else {
            Some(Value::Scalar(value))
        }
    }
}

fn meaning(
    st: &VerifyState,
    op: BinOp,
    fields: Fields,
    value: impl Fn(usize, &str, &Type) -> Option<Value>,
) -> Option<(Formula, Formula)> {
    let mut terms = Vec::new();
    for (path, ty) in fields {
        let term = match (value(0, &path, &ty)?, value(1, &path, &ty)?) {
            (Value::Scalar(a), Value::Scalar(b))
                if ty == Type::Bool
                    && [&a, &b]
                        .into_iter()
                        .any(|v| single_var(v).is_some_and(|s| st.bool_defs.contains_key(s))) =>
            {
                crate::smt_bridge::bool_equality(
                    BinOp::Eq,
                    st.bool_meaning(&a),
                    st.bool_meaning(&b),
                )
                .0
            }
            (Value::Scalar(a), Value::Scalar(b)) => Formula::eq(a, b),
            (Value::Float(a), Value::Float(b)) => compare(BinOp::Eq, &a, &b)?,
            _ => return None,
        };
        terms.push(term);
    }
    let same = if terms.is_empty() {
        Formula::True
    } else {
        Formula::And(terms)
    };
    let different = Formula::negation(same.clone());
    Some(if op == BinOp::Eq {
        (same, different)
    } else {
        (different, same)
    })
}

impl UnitCx<'_, '_> {
    fn struct_operand(&self, ty: &Type) -> bool {
        matches!(ty, Type::Struct(_))
            || matches!(ty, Type::Generic { name, .. } if self.structs.contains_key(name))
    }

    pub(crate) fn equality_fields(&self, krate: &str, ty: &Type) -> Option<Fields> {
        let mut fields = Vec::new();
        self.collect_equality_fields(krate, ty, "", &mut fields)?;
        Some(fields)
    }

    fn collect_equality_fields(
        &self,
        krate: &str,
        ty: &Type,
        prefix: &str,
        out: &mut Fields,
    ) -> Option<()> {
        let (name, args) = match ty {
            Type::Struct(name) => (name, &[][..]),
            Type::Generic { name, args } => (name, args.as_slice()),
            _ => return None,
        };
        let decl = self.types.struct_decl(krate, name)?;
        if decl.is_opaque
            || decl.type_params.len() != args.len()
            || self.drop_info.is_move_only(ty)
            || self.struct_shape(name, args).paths > crate::shapes::EXPANDED_PATH_LIMIT
        {
            return None;
        }
        for (field, ty, _) in self.struct_fields_substituted(name, args)? {
            let path = format!("{prefix}{field}");
            if self.struct_operand(&ty) {
                self.collect_equality_fields(krate, &ty, &format!("{path}."), out)?;
            } else if ty.is_numeric()
                || ty == Type::Bool
                || matches!(&ty, Type::Enum(n) if self.enums.contains_key(n) && !self.is_payload_enum(n))
            {
                out.push((path, ty));
            } else {
                return None;
            }
        }
        Some(())
    }

    pub(crate) fn struct_comparison(
        &self,
        krate: &str,
        op: BinOp,
        a: Option<&Type>,
        b: Option<&Type>,
    ) -> Option<Result<Fields, &'static str>> {
        if ![a, b]
            .into_iter()
            .flatten()
            .any(|ty| self.struct_operand(ty))
        {
            return None;
        }
        let fields = a
            .filter(|_| matches!(op, BinOp::Eq | BinOp::Ne) && a == b)
            .and_then(|ty| self.equality_fields(krate, ty));
        Some(fields.ok_or(
            "struct equality requires the same copyable, transparent struct with comparable fields",
        ))
    }

    pub(crate) fn evaluated_struct_equality(
        &self,
        st: &VerifyState,
        op: BinOp,
        fields: Fields,
        sides: [(&ExprInfo, &Expr); 2],
        left_ssas: &HashMap<String, String>,
    ) -> Option<(Formula, Formula)> {
        meaning(st, op, fields, |i, path, ty| {
            let (info, expr) = sides[i];
            let ssa = if let Some(root) = field_path(expr) {
                let map = if i == 0 { left_ssas } else { &st.ssa_map };
                map.get(&format!("{root}.{path}"))?
            } else {
                info.struct_field_ssas.get(path)?
            };
            st.equality_value(ty, LinExpr::var(ssa))
        })
    }

    fn contract_operand_type(&self, st: &VerifyState, e: &Expr) -> Option<Type> {
        match &e.kind {
            ExprKind::StructLit {
                name, type_args, ..
            } if type_args.is_empty() => Some(Type::Struct(name.clone())),
            ExprKind::StructLit {
                name, type_args, ..
            } => Some(Type::Generic {
                name: name.clone(),
                args: type_args.clone(),
            }),
            ExprKind::Var(name) => match crate::old::old_path(name) {
                Some(path) => self.resolve_ssa_key_type(st, path),
                None => self.place_type(st, e),
            },
            _ => self.place_type(st, e),
        }
    }

    pub(crate) fn constructor_fields(
        &self,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        expr: &Expr,
        ty: &Type,
    ) -> Option<Vec<(String, LinExpr)>> {
        if !matches!(expr.kind, ExprKind::StructLit { .. })
            || &self.contract_operand_type(st, expr)? != ty
        {
            return None;
        }
        let mut bindings = Vec::new();
        for (path, field_ty) in self.equality_fields(&st.crate_name, ty)? {
            if let Value::Scalar(value) = self.contract_field(st, subst, expr, &path, &field_ty)? {
                bindings.push((path, value));
            }
        }
        Some(bindings)
    }

    fn contract_field(
        &self,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
        expr: &Expr,
        path: &str,
        ty: &Type,
    ) -> Option<Value> {
        if let ExprKind::StructLit { name, fields, .. } = &expr.kind {
            if fields.len() != self.structs.get(name)?.len() {
                return None;
            }
            let (field, rest) = path.split_once('.').unwrap_or((path, ""));
            let child = &fields.iter().find(|(key, _)| key == field)?.1;
            if !rest.is_empty() {
                let parent = self.contract_operand_type(st, expr)?;
                let expected = self.resolve_field_chain_type(&parent, &[field.to_string()])?;
                if self.contract_operand_type(st, child)? != expected {
                    return None;
                }
            }
            return self.contract_field(st, subst, child, rest, ty);
        }
        if path.is_empty() {
            let literal = match &expr.kind {
                ExprKind::UnOp(UnOp::Neg, inner) => &inner.kind,
                kind => kind,
            };
            match literal {
                ExprKind::Bool(b)
                    if *ty == Type::Bool && matches!(expr.kind, ExprKind::Bool(_)) =>
                {
                    return Some(Value::Scalar(LinExpr::constant(i128::from(*b))));
                }
                ExprKind::Call { callee, .. }
                    if *ty == Type::I64
                        && matches!(callee.as_str(), "mem.size_of" | "mem.align_of") =>
                {
                    return Some(Value::Scalar(self.expr_to_lin(expr, st, subst)?));
                }
                ExprKind::Int(_) if ty.is_integer() => {
                    let (lo, hi) = ty.int_bounds()?;
                    let n = self.expr_to_lin(expr, st, subst)?.as_const()?;
                    return (lo..=hi)
                        .contains(&n)
                        .then(|| Value::Scalar(LinExpr::constant(n)));
                }
                ExprKind::Float(_) if ty.is_float() => {
                    let value = self
                        .float_value(expr, st, subst)?
                        .widen_to(Width::of(ty)?)?;
                    return Some(Value::Float(value));
                }
                _ if self.place_type(st, expr).as_ref() == Some(ty) => {}
                _ => return None,
            }
        }
        let mut key = field_path(expr)?;
        if !path.is_empty() {
            key.push('.');
            key.push_str(path);
        }
        let value = subst.get(&key).cloned().or_else(|| {
            if subst.contains_key(crate::content::ENTRY_ONLY)
                || crate::shapes::hidden_by_truncation(subst, &key)
            {
                return None;
            }
            st.ssa_map.get(&key).map(LinExpr::var)
        })?;
        st.equality_value(ty, value)
    }

    pub(crate) fn struct_comparison_meaning(
        &self,
        op: BinOp,
        l: &Expr,
        r: &Expr,
        st: &VerifyState,
        subst: &HashMap<String, LinExpr>,
    ) -> Option<Option<(Formula, Formula)>> {
        let a = self.contract_operand_type(st, l);
        let b = self.contract_operand_type(st, r);
        let fields = self.struct_comparison(&st.crate_name, op, a.as_ref(), b.as_ref())?;
        Some(fields.ok().and_then(|fields| {
            meaning(st, op, fields, |i, path, ty| {
                self.contract_field(st, subst, [l, r][i], path, ty)
            })
        }))
    }
}
