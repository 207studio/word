use std::collections::HashMap;
use word_ast::ast::Type;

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
