use std::collections::HashMap;
use word_ast::ast::Type;

pub(crate) type Subst = HashMap<String, Type>;

pub(crate) fn zip_subst(params: &[String], args: &[Type]) -> Subst {
    params.iter().cloned().zip(args.iter().cloned()).collect()
}

pub(crate) fn mentions_params(ty: &Type) -> bool {
    match ty {
        Type::TypeParam(_) => true,
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => mentions_params(e),
        Type::Generic { args, .. } => args.iter().any(mentions_params),
        _ => false,
    }
}

pub(crate) fn parametric(ty: Type) -> Option<Type> {
    mentions_params(&ty).then_some(ty)
}

pub(crate) fn all_bound(ty: &Type, is_bound: &dyn Fn(&str) -> bool) -> bool {
    match ty {
        Type::TypeParam(p) => is_bound(p),
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => all_bound(e, is_bound),
        Type::Generic { args, .. } => args.iter().all(|a| all_bound(a, is_bound)),
        _ => true,
    }
}
