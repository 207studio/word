use word_ast::ast::{Expr, ExprKind};

/// Returns `true` iff `callee` is a built-in WORD intrinsic rather than a user-defined function.
pub fn is_builtin_callee(callee: &str) -> bool {
    callee.starts_with("io.")
        || callee.starts_with("os.")
        || callee.starts_with("mem.")
        || callee.starts_with("str.")
        || callee.starts_with("clock.")
        || callee == "time.sleep_ms"
        || callee.starts_with("hw.")
        || callee.starts_with("slice.")
        || callee.starts_with("fs.")
        || callee.starts_with("net.")
        || (callee != "map_get" && word_ast::is_spec_collection_call(callee))
        || matches!(
            callee,
            "bits_i64_to_u64"
                | "bits_u64_to_i64"
                | "min"
                | "max"
                | "sat_sub"
                | "wrapping_add"
                | "wrapping_sub"
                | "wrapping_mul"
        )
        || matches!(
            callee,
            "old"
                | "assert"
                | "map_value"
                | "fmt.float_byte"
                | "math.sqrt_f64"
                | "bits.popcount"
                | "bits.clz"
                | "bits.ctz"
                | "rt.trap"
                | "atomic.load"
                | "atomic.store"
                | "atomic.cas"
                | "atomic.fetch_add"
                | "sync.wait"
                | "sync.wake_one"
                | "thread.spawn"
                | "thread.join"
                | "thread.wait"
        )
}

pub(crate) fn spawn_target(callee: &str, args: &[Expr]) -> Option<String> {
    if callee != "thread.spawn" {
        return None;
    }
    match &args.first()?.kind {
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload: None,
            ..
        } => Some(format!("{}::{}", enum_name, variant)),
        _ => None,
    }
}
