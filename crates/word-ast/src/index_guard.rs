use crate::ast::{Expr, ExprKind, FnDecl, Ownership, StructDecl, Subject, Type};
use std::collections::HashSet;

pub struct IndexGuard<'a> {
    pub receiver: &'a str,
    pub upper: &'a Expr,
    pub fields: Vec<String>,
}

fn components(mut expr: &Expr) -> Option<Vec<&str>> {
    let mut path = Vec::new();
    while let ExprKind::FieldAccess(base, field) = &expr.kind {
        path.push(field.as_str());
        expr = base;
    }
    let ExprKind::Var(root) = &expr.kind else {
        return None;
    };
    path.push(root);
    Some(path)
}

fn projection<'a>(
    mut decl: &'a StructDecl,
    mut pending: Vec<&'a str>,
    mut sequence: Option<&Type>,
    lookup: &impl Fn(&str, &str) -> Option<&'a StructDecl>,
) -> Option<Vec<String>> {
    let mut expanded = HashSet::new();
    let mut path = Vec::new();
    while let Some(name) = pending.pop() {
        if let Some(model) = decl.models.iter().find(|m| m.name == name) {
            if model.is_ghost
                || !pending.is_empty()
                || !expanded.insert((&decl.crate_name, &decl.name, name))
            {
                return None;
            }
            if model.ty != *sequence.unwrap_or(&Type::I64) {
                return None;
            }
            let mut expr = &model.expr;
            if let ExprKind::Call { callee, args, .. } = &expr.kind {
                sequence.take()?;
                expr = match (callee.as_str(), args.as_slice()) {
                    ("trusted_model", [length]) | ("seq_view", [_, length]) => length,
                    _ => return None,
                };
            }
            pending = components(expr)?;
        } else {
            let (_, ty) = decl.fields.iter().find(|(field, _)| field == name)?;
            path.push(name.into());
            if pending.is_empty() {
                return (!expanded.is_empty() && sequence.is_none() && *ty == Type::I64)
                    .then_some(path);
            }
            let Type::Struct(child) = ty else { return None };
            decl = lookup(&decl.crate_name, child)?;
        }
    }
    None
}

pub fn resolve<'a>(
    sig: &'a FnDecl,
    lookup: impl Fn(&str, &str) -> Option<&'a StructDecl>,
) -> Option<IndexGuard<'a>> {
    let [receiver, index, rest @ ..] = sig.params.as_slice() else {
        return None;
    };
    if !sig.is_pub
        || sig.method_name.is_none()
        || sig.is_proof()
        || sig.is_extern_c
        || sig.ret_ownership != Ownership::Copy
        || index.ty != Type::I64
        || index.ownership != Ownership::Copy
    {
        return None;
    }
    let range = index.refinement.as_ref()?.range_spec()?;
    let mut bound = components(range.upper)?;
    if range.subject != Subject::Param(())
        || range.upper_closed
        || !matches!(range.lower.kind, ExprKind::Int(0))
        || bound.pop()? != receiver.name
    {
        return None;
    }
    let Type::Struct(name) = &receiver.ty else {
        return None;
    };
    let decl = lookup(&sig.crate_name, name)?;
    let mut models = decl.models.iter().filter(
        |m| matches!(&m.ty, Type::Generic { name, .. } if matches!(name.as_str(), "Seq" | "Map")),
    );
    let model = models.next()?;
    let Type::Generic { name, args } = &model.ty else {
        return None;
    };
    if decl.crate_name != sig.crate_name || models.next().is_some() || name != "Seq" {
        return None;
    }
    let [element] = args.as_slice() else {
        return None;
    };
    match (receiver.ownership, rest, &sig.ret_ty) {
        (Ownership::View, [], ty) if ty == element => {}
        (Ownership::Inout, [value], Type::Unit)
            if value.ty == *element
                && matches!(value.ownership, Ownership::Own | Ownership::Copy) => {}
        _ => return None,
    }
    let length = projection(decl, bound, None, &lookup)?;
    let extent = projection(decl, vec![&model.name], Some(&model.ty), &lookup)?;
    (length == extent).then_some(IndexGuard {
        receiver: &receiver.name,
        upper: range.upper,
        fields: length,
    })
}
