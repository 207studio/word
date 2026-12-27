use word_ast::ast::*;

use super::{strip_qualifier, LocalTypes, SurfaceResolver};

impl SurfaceResolver {
    pub(super) fn lower_print_string(&self, args: &mut [Expr], env: &LocalTypes) {
        let [arg] = args else { return };
        let Some(owner) = self.string_type(arg, env) else {
            return;
        };
        let value = Expr {
            kind: std::mem::replace(&mut arg.kind, ExprKind::Unit),
            span: arg.span,
        };
        arg.kind = ExprKind::Call {
            callee: self.string_helper(&owner, "string_as_slice"),
            args: vec![value],
            type_args: Vec::new(),
        };
    }

    fn string_type(&self, expr: &Expr, env: &LocalTypes) -> Option<String> {
        match self.infer_expr_ty(expr, env)? {
            Type::Struct(name) if strip_qualifier(&name) == "String" => Some(name),
            _ => None,
        }
    }

    fn string_helper(&self, owner: &str, helper: &str) -> String {
        let prefix = owner.trim_end_matches("String");
        let qualified = format!("{prefix}{helper}");
        if self.fn_sigs.contains_key(&qualified) {
            return qualified;
        }
        let mut candidates = self.fn_sigs.iter().filter(|(name, sig)| {
            strip_qualifier(name) == helper
                && matches!(sig.param_tys.first(), Some(Type::Struct(ty)) if ty == owner)
        });
        match (candidates.next(), candidates.next()) {
            (Some((name, _)), None) => name.clone(),
            _ => qualified,
        }
    }

    pub(super) fn lower_string_adds(&self, expr: &mut Expr, env: &LocalTypes) {
        let mut first = &*expr;
        while let ExprKind::BinOp(_, left, _) = &first.kind {
            first = left;
        }
        let Some(owner) = self.string_type(first, env) else {
            let mut node = expr;
            while let ExprKind::BinOp(_, left, right) = &mut node.kind {
                if matches!(right.kind, ExprKind::BinOp(_, _, _)) {
                    self.lower_string_adds(right, env);
                }
                node = left;
            }
            return;
        };
        let mut steps = Vec::new();
        let mut base = std::mem::replace(
            expr,
            Expr {
                kind: ExprKind::Unit,
                span: expr.span,
            },
        );
        while let ExprKind::BinOp(op, left, right) = base.kind {
            steps.push((op, base.span, right));
            base = *left;
        }
        let mut concat = true;
        for (op, span, mut right) in steps.into_iter().rev() {
            if matches!(right.kind, ExprKind::BinOp(_, _, _)) {
                self.lower_string_adds(&mut right, env);
            }
            let helper = if concat && op == BinOp::Add {
                match self.infer_expr_ty(&right, env) {
                    Some(Type::Slice(elem)) if *elem == Type::U8 => Some("string_concat_bytes"),
                    Some(Type::Struct(ty)) if ty == owner => Some("string_concat"),
                    _ => None,
                }
            } else {
                None
            };
            concat = helper.is_some();
            let kind = match helper {
                Some(helper) => ExprKind::Call {
                    callee: self.string_helper(&owner, helper),
                    args: vec![base, *right],
                    type_args: Vec::new(),
                },
                None => ExprKind::BinOp(op, Box::new(base), right),
            };
            base = Expr { kind, span };
        }
        *expr = base;
    }
}
