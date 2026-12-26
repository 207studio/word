use word_ast::ast::*;

use crate::state::ExprInfo;
use crate::UnitCx;

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum StorePath {
    Whole,
    Inside,
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn check_caller_store(
        &mut self,
        f: &FnDecl,
        root: &str,
        path: StorePath,
        value: &ExprInfo,
        span: &Span,
    ) {
        if !value.is_stack_slice && value.stack_struct_fields.is_empty() {
            return;
        }
        let Some(param) = f.params.iter().find(|p| p.name == root) else {
            return;
        };
        if self.copies_aggregate(param.ownership, &param.ty) {
            return;
        }
        let by_value = !matches!(
            param.ty,
            Type::Struct(_)
                | Type::Enum(_)
                | Type::Generic { .. }
                | Type::TypeParam(_)
                | Type::Array(..)
                | Type::NamedArray(..)
        );
        if path == StorePath::Whole
            && param.ownership != Ownership::Inout
            && (by_value || param.ownership != Ownership::Copy)
        {
            return;
        }
        self.emit_fn_diag(
            f,
            "E_STACK_ESCAPE",
            span,
            format!(
                "stack escape: cannot store a local stack-backed slice into caller parameter `{}`",
                root
            ),
            Some("stack-backed slice does not escape via parameter mutation".to_string()),
            "use a caller-provided slice or heap buffer instead of `slice.from_array`".to_string(),
        );
    }
}
