use std::collections::{HashMap, HashSet};

use word_ast::ast::*;

use super::{collect_ident_names_expr, MethodImpl};

pub(super) fn strip_module_path(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

pub(super) fn strip_qualifier(name: &str) -> &str {
    let s = name.rsplit("::").next().unwrap_or(name);
    if tuple_arity(s).is_some() {
        return s;
    }
    if let Some((_, tail)) = s.rsplit_once("__") {
        tail
    } else {
        s
    }
}

pub(super) fn ty_mentions_any_tp(ty: &Type, tps: &HashSet<&str>) -> bool {
    match ty {
        Type::TypeParam(p) => tps.contains(p.as_str()),
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => ty_mentions_any_tp(e, tps),
        Type::Generic { args, .. } => args.iter().any(|a| ty_mentions_any_tp(a, tps)),
        _ => false,
    }
}

pub(super) fn impl_names(impls: &[&MethodImpl]) -> String {
    let names: Vec<&str> = impls.iter().map(|m| m.fname.as_str()).collect();
    names.join(", ")
}

pub(super) fn is_open_owner(owner: &Type) -> bool {
    matches!(owner, Type::Generic { args, .. } if args.iter().all(|a| *a == Type::Infer))
}

pub(super) fn ty_has_type_param(ty: &Type) -> bool {
    match ty {
        Type::TypeParam(_) => true,
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => ty_has_type_param(e),
        Type::Generic { args, .. } => args.iter().any(ty_has_type_param),
        _ => false,
    }
}

pub(super) fn may_be_same_type(a: &Type, b: &Type) -> bool {
    match (a, b) {
        (Type::Infer, _) | (_, Type::Infer) => true,
        (Type::Array(x, n), Type::Array(y, m)) => n == m && may_be_same_type(x, y),
        (Type::NamedArray(x, n), Type::NamedArray(y, m)) => n == m && may_be_same_type(x, y),
        (Type::Slice(x), Type::Slice(y)) => may_be_same_type(x, y),
        (Type::Generic { name: n, args: x }, Type::Generic { name: m, args: y }) => {
            n == m && x.len() == y.len() && x.iter().zip(y).all(|(p, q)| may_be_same_type(p, q))
        }
        _ => a.display() == b.display(),
    }
}

pub(super) fn parse_impl_owner(owner: &str, tps: &[String]) -> Type {
    let owner = owner.trim();
    if tps.iter().any(|tp| tp == owner) {
        Type::Struct(owner.to_string())
    } else {
        parse_owner_pattern(owner, tps)
    }
}

fn parse_owner_pattern(pat: &str, tps: &[String]) -> Type {
    let pat = pat.trim();
    if tps.iter().any(|tp| tp == pat) {
        return Type::TypeParam(pat.to_string());
    }
    if let Some(inner) = pat.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        if inner.trim().is_empty() {
            return Type::Unit;
        }
        let args: Vec<_> = split_top_level_commas(inner)
            .into_iter()
            .map(|p| parse_owner_pattern(p, tps))
            .collect();
        return Type::Generic {
            name: format!("__word_tuple{}", args.len()),
            args,
        };
    }
    if let Some(inner) = pat.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        return match split_top_level_semi(inner) {
            Some((elem, len)) => Type::NamedArray(
                Box::new(parse_owner_pattern(elem, tps)),
                len.trim().to_string(),
            ),
            None => Type::Slice(Box::new(parse_owner_pattern(inner, tps))),
        };
    }
    if let Some((head, rest)) = pat.split_once('<') {
        if let Some(inner) = rest.strip_suffix('>') {
            let mut args: Vec<Type> = split_top_level_commas(inner)
                .into_iter()
                .map(|a| parse_owner_pattern(a, tps))
                .collect();
            return if head.trim() == "Slice" && args.len() == 1 {
                Type::Slice(Box::new(args.remove(0)))
            } else {
                Type::Generic {
                    name: head.trim().to_string(),
                    args,
                }
            };
        }
    }
    Type::Struct(pat.to_string())
}

pub(super) fn expr_needs_context(expr: &Expr) -> bool {
    let mut names = HashSet::new();
    collect_ident_names_expr(expr, &mut names);
    names.contains("")
}

fn split_top_level_semi(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '<' | '[' | '(' => depth += 1,
            '>' | ']' | ')' => depth = depth.saturating_sub(1),
            ';' if depth == 0 => return Some((&s[..i], &s[i + 1..])),
            _ => {}
        }
    }
    None
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '<' | '[' | '(' => depth += 1,
            '>' | ']' | ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&s[start..]);
    out
}

pub(super) fn nominal_type_name(ty: &Type) -> Option<&str> {
    match ty {
        Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => Some(n.as_str()),
        Type::Resource { name, .. } => Some(name.as_str()),
        Type::I64 => Some("i64"),
        Type::I32 => Some("i32"),
        Type::I16 => Some("i16"),
        Type::I8 => Some("i8"),
        Type::U64 => Some("u64"),
        Type::U32 => Some("u32"),
        Type::U16 => Some("u16"),
        Type::U8 => Some("u8"),
        Type::Usize => Some("usize"),
        Type::F32 => Some("f32"),
        Type::F64 => Some("f64"),
        Type::Bool => Some("bool"),
        _ => None,
    }
}

pub(super) fn enum_name_and_args(ty: &Type) -> Option<(String, Vec<Type>)> {
    match ty {
        Type::Enum(n) => Some((n.clone(), Vec::new())),
        Type::Generic { name, args } if !stored_family(name) => Some((name.clone(), args.clone())),
        _ => None,
    }
}

pub(super) fn elem_ty(ty: &Type) -> Option<Type> {
    match ty {
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => Some((**e).clone()),
        _ => None,
    }
}

pub(super) fn unify_type_params(pat: &Type, actual: &Type, subst: &mut HashMap<String, Type>) {
    match (pat, actual) {
        (Type::TypeParam(p), t) if *t != Type::Infer => {
            subst.entry(p.clone()).or_insert_with(|| t.clone());
        }
        (Type::Slice(a), Type::Slice(b))
        | (Type::Array(a, _), Type::Array(b, _))
        | (Type::NamedArray(a, _), Type::NamedArray(b, _)) => unify_type_params(a, b, subst),
        (Type::Generic { name: n1, args: a1 }, Type::Generic { name: n2, args: a2 })
            if strip_qualifier(n1) == strip_qualifier(n2) && a1.len() == a2.len() =>
        {
            for (x, y) in a1.iter().zip(a2.iter()) {
                unify_type_params(x, y, subst);
            }
        }
        _ => {}
    }
}

pub(super) fn substitute_type(ty: &Type, subst: &HashMap<String, Type>) -> Type {
    if subst.is_empty() {
        return ty.clone();
    }
    match ty {
        Type::TypeParam(p) => subst.get(p).cloned().unwrap_or_else(|| ty.clone()),
        Type::Slice(e) => Type::Slice(Box::new(substitute_type(e, subst))),
        Type::Array(e, n) => Type::Array(Box::new(substitute_type(e, subst)), *n),
        Type::NamedArray(e, n) => Type::NamedArray(Box::new(substitute_type(e, subst)), n.clone()),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| substitute_type(a, subst)).collect(),
        },
        other => other.clone(),
    }
}
