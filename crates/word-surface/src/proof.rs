use word_ast::{CollectionKind, ModelField, SpecRead, StructDecl, Type};

pub fn builtin(callee: &str) -> bool {
    word_ast::is_proof_collection_call(callee) || matches!(callee, "old" | "assert")
}

pub fn model(decl: &StructDecl, kind: CollectionKind) -> Option<&ModelField> {
    if decl.collection_kind()? != kind {
        return None;
    }
    decl.models
        .iter()
        .find(|m| m.ty.collection_kind() == Some(kind))
}

pub fn projection(callee: &str) -> Option<CollectionKind> {
    match SpecRead::parse(callee) {
        Some(read) if SpecRead::model_only(callee) || read == SpecRead::Membership => {
            Some(read.collection_kind())
        }
        None if callee == "seq_view" => Some(CollectionKind::Vector),
        _ => None,
    }
}

fn seq(element: Type) -> Type {
    Type::Generic {
        name: "Seq".into(),
        args: vec![element],
    }
}

pub fn hint(callee: &str, expected: Option<&Type>) -> Option<Type> {
    if let Some(read) = SpecRead::parse(callee) {
        let ty = expected?;
        return match read {
            SpecRead::Sequence if !SpecRead::model_only(callee) => Some(seq(ty.clone())),
            SpecRead::CheckedValue => Some(Type::Generic {
                name: "Map".into(),
                args: vec![Type::Infer, ty.clone()],
            }),
            _ => None,
        };
    }
    match (callee, expected?) {
        ("trusted_model", Type::Generic { name, .. }) if matches!(name.as_str(), "Seq" | "Map") => {
            Some(Type::I64)
        }
        (
            "seq_empty" | "seq_push" | "seq_set" | "seq_swap" | "seq_pop",
            ty @ Type::Generic { name, .. },
        ) if name == "Seq" => Some(ty.clone()),
        (
            "map_empty" | "map_put" | "map_del" | "map_put_if_absent" | "map_update_at",
            ty @ Type::Generic { name, .. },
        ) if name == "Map" => Some(ty.clone()),
        ("old", ty) => Some(ty.clone()),
        _ => None,
    }
}

pub fn argument<'a>(callee: &str, index: usize, source: Option<&'a Type>) -> Option<&'a Type> {
    let params = match source {
        Some(Type::Generic { name, args }) if matches!(name.as_str(), "Seq" | "Map") => {
            args.as_slice()
        }
        _ => &[],
    };
    match (callee, index) {
        ("trusted_model" | "assert", 0) => source.or(Some(&Type::Bool)),
        (_, 0) | ("same_value", 1) => source,
        ("seq_push", 1) | ("seq_set", 2) => params.first(),
        ("map_put" | "map_put_if_absent" | "map_update_at" | "map_del", n) => {
            params.get(n - 1).filter(|ty| **ty != Type::Infer)
        }
        (_, 1)
            if SpecRead::parse(callee)
                .is_some_and(|r| r.collection_kind() == CollectionKind::Map) =>
        {
            params.first().filter(|ty| **ty != Type::Infer)
        }
        ("perm", _) => None,
        _ => Some(&Type::I64),
    }
}

pub fn result(callee: &str, source: Option<Type>, expected: Option<&Type>) -> Option<Type> {
    if let Some(read) = SpecRead::parse(callee) {
        return read.result(source);
    }
    match callee {
        "trusted_model" if matches!(expected, Some(Type::Generic { name, .. }) if matches!(name.as_str(), "Seq" | "Map")) => {
            expected.cloned()
        }
        "assert" => Some(Type::Unit),
        "seq_len" | "map_len_spec" => Some(Type::I64),
        "perm" | "trusted_model" | "same_value" => Some(Type::Bool),
        "seq_view" => match source? {
            Type::Array(t, _) | Type::NamedArray(t, _) | Type::Slice(t) => Some(seq(*t)),
            Type::Generic { name, args } if name == "Seq" && args.len() == 1 => {
                Some(Type::Generic { name, args })
            }
            _ => None,
        },
        _ => source,
    }
}
