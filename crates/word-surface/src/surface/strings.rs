use word_ast::ast::*;

use super::{
    collect_ident_names_expr, is_place_expr, strip_qualifier, LocalTypes, SurfaceResolver,
};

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

    pub(super) fn string_type(&self, expr: &Expr, env: &LocalTypes) -> Option<String> {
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

    fn equality_helper(&self, owner: &str) -> Option<String> {
        let callee = self.string_helper(owner, "string_eq");
        let sig = self.fn_sigs.get(&callee)?;
        let decl = self.structs.get(owner)?;
        (decl.is_opaque
            && sig.crate_name == decl.crate_name
            && sig.is_pub
            && sig.param_modes == [Ownership::View, Ownership::View]
            && sig
                .param_tys
                .iter()
                .all(|ty| matches!(ty, Type::Struct(s) if s == owner))
            && sig.ret_ty == Type::Bool)
            .then_some(callee)
    }

    fn borrowed_operator(&self, callee: String, mut args: Vec<Expr>, span: Span) -> ExprKind {
        let is_place = |e: &Expr| {
            is_place_expr(e)
                || matches!(&e.kind, ExprKind::Call { callee, .. }
                if self.fn_sigs.get(callee).is_some_and(|sig| matches!(sig.ret_mode, Ownership::View | Ownership::Inout)))
        };
        let types = self
            .fn_sigs
            .get(&callee)
            .map_or(&[][..], |sig| sig.param_tys.as_slice());
        let Some(last) = args
            .iter()
            .zip(types)
            .rposition(|(e, ty)| self.drops.is_move_only(ty) && !is_place(e))
        else {
            return ExprKind::Call {
                callee,
                args,
                type_args: Vec::new(),
            };
        };
        let mut used = std::collections::HashSet::new();
        for e in &args {
            collect_ident_names_expr(e, &mut used);
        }
        let mut body = Vec::new();
        for (i, arg) in args[..=last].iter_mut().enumerate() {
            let mut name = format!("__operand_{i}");
            while used.contains(&name) || self.fn_sigs.contains_key(&name) {
                name.push('_');
            }
            let span = arg.span;
            let ownership = if is_place(arg) {
                Ownership::View
            } else {
                Ownership::Own
            };
            let value = std::mem::replace(
                arg,
                Expr {
                    kind: ExprKind::Var(name.clone()),
                    span,
                },
            );
            body.push(Stmt {
                span,
                kind: StmtKind::Let {
                    name,
                    ownership,
                    ty: Type::Infer,
                    refinement: None,
                    value,
                },
            });
        }
        body.push(Stmt {
            span,
            kind: StmtKind::Expr(Expr {
                span,
                kind: ExprKind::Call {
                    callee,
                    args,
                    type_args: Vec::new(),
                },
            }),
        });
        ExprKind::MatchExpr {
            scrutinee: Box::new(Expr {
                span,
                kind: ExprKind::Bool(true),
            }),
            arms: vec![MatchArm {
                origin: Default::default(),
                inout: false,
                pattern: None,
                binding: None,
                body,
            }],
        }
    }

    pub(super) fn lower_string_ops(&self, expr: &mut Expr, env: &LocalTypes) {
        let mut first = &*expr;
        while let ExprKind::BinOp(_, left, _) = &first.kind {
            first = left;
        }
        let Some(owner) = self.string_type(first, env) else {
            let mut node = expr;
            while let ExprKind::BinOp(_, left, right) = &mut node.kind {
                if matches!(right.kind, ExprKind::BinOp(_, _, _)) {
                    self.lower_string_ops(right, env);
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
        let mut is_string = true;
        for (op, span, mut right) in steps.into_iter().rev() {
            if matches!(right.kind, ExprKind::BinOp(_, _, _)) {
                self.lower_string_ops(&mut right, env);
            }
            let helper = if is_string {
                match (op, self.infer_expr_ty(&right, env)) {
                    (BinOp::Add, Some(Type::Slice(elem))) if *elem == Type::U8 => {
                        Some(self.string_helper(&owner, "string_concat_bytes"))
                    }
                    (BinOp::Add, Some(Type::Struct(ty))) if ty == owner => {
                        Some(self.string_helper(&owner, "string_concat"))
                    }
                    (BinOp::Eq | BinOp::Ne, Some(Type::Struct(ty)))
                        if !env.proof && ty == owner =>
                    {
                        self.equality_helper(&owner)
                    }
                    _ => None,
                }
            } else {
                None
            };
            is_string = op == BinOp::Add && helper.is_some();
            let kind = match helper {
                Some(callee) => {
                    let call = self.borrowed_operator(callee, vec![base, *right], span);
                    if op == BinOp::Ne {
                        ExprKind::UnOp(UnOp::Not, Box::new(Expr { kind: call, span }))
                    } else {
                        call
                    }
                }
                None => ExprKind::BinOp(op, Box::new(base), right),
            };
            base = Expr { kind, span };
        }
        *expr = base;
    }
}
