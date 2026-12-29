use std::collections::HashMap;
use word_ast::ast::{ClosureExpr, Type};

pub(crate) fn mangle_type(ty: &Type, consts: &HashMap<String, i64>) -> String {
    match ty {
        Type::Array(elem, n) => format!("arr_{}_{}", mangle_type(elem, consts), n),
        Type::NamedArray(elem, name) => {
            let len = consts
                .get(name)
                .map_or_else(|| name.replace("::", "__"), i64::to_string);
            format!("arr_{}_{}", mangle_type(elem, consts), len)
        }
        Type::Slice(elem) => format!("slice_{}", mangle_type(elem, consts)),
        Type::Struct(name) | Type::Enum(name) => name.replace("::", "__"),
        Type::Resource { name, state } => format!("res_{}_{}", name.replace("::", "__"), state),
        Type::Generic { name, args } => mangle_instance(&name.replace("::", "__"), args, consts),
        Type::Unit => "unit".to_string(),
        _ => ty.display(),
    }
}

pub(crate) fn mangle_instance(base: &str, args: &[Type], consts: &HashMap<String, i64>) -> String {
    let mut out = base.to_string();
    for arg in args {
        out.push_str("__");
        out.push_str(&mangle_type(arg, consts));
    }
    out
}

pub(crate) fn fingerprint(key: &impl std::hash::Hash) -> u64 {
    use std::hash::Hasher;
    let mut state = std::collections::hash_map::DefaultHasher::new();
    key.hash(&mut state);
    state.finish()
}

pub(crate) fn closure_source(closure: &ClosureExpr) -> String {
    let source = closure.to_source();
    if !source.contains("__pattern_") {
        return source;
    }
    let mut names = HashMap::new();
    let mut canonical = String::with_capacity(source.len());
    let mut quoted = false;
    let mut escaped = false;
    let delimiter = |c: char| c != '_' && !c.is_alphanumeric();
    for part in source.split_inclusive(delimiter) {
        if !quoted && part.starts_with("__pattern_") {
            let name = part.trim_end_matches(delimiter);
            let next = names.len();
            let alias = names
                .entry(name)
                .or_insert_with(|| format!("__pattern_{next}"));
            canonical.push_str(alias);
            canonical.push_str(&part[name.len()..]);
        } else {
            canonical.push_str(part);
        }
        if part.ends_with('"') && !escaped {
            quoted = !quoted;
        }
        escaped = part.ends_with('\\') && !escaped;
    }
    canonical
}

pub(crate) fn mangle_body(argument: &word_hir::StaticArg, definition: u64) -> String {
    format!("__closure_{:016x}", fingerprint(&(argument, definition)))
}

pub(crate) fn mangle_static(
    base: &str,
    args: &[Type],
    callbacks: &crate::closure::Specialization,
) -> String {
    let key = word_hir::InstanceKey {
        definition: base.to_owned(),
        concrete_type_args: args.to_vec(),
        ordered_static_args: callbacks
            .iter()
            .map(|(_, callback)| callback.argument.clone())
            .collect(),
    };
    format!("{base}__g_{:016x}", fingerprint(&(key, callbacks)))
}
