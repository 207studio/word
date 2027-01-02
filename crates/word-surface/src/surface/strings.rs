use word_ast::ast::*;

use super::{
    collect_ident_names_expr, is_place_expr, strip_qualifier, LocalTypes, SurfaceResolver,
};

const OUTPUT_DEPTH: usize = 4;

impl SurfaceResolver {
    pub(super) fn output_scalar(&self, arg: &mut Expr, ty: &Type) -> Option<&'static str> {
        Some(match ty {
            Type::I64 => "push_i64",
            Type::I8 | Type::I16 | Type::I32 | Type::U8 | Type::U16 | Type::U32 => {
                arg.kind = ExprKind::Cast(Box::new(super::take_expr(arg)), Type::I64);
                "push_i64"
            }
            Type::U64 => "push_u64",
            Type::Bool => "push_bool",
            Type::F64 => "push_f64",
            Type::F32 => {
                arg.kind = ExprKind::Cast(Box::new(super::take_expr(arg)), Type::F64);
                "push_f64"
            }
            Type::Slice(elem) if **elem == Type::U8 => "push_str",
            Type::Struct(owner) if strip_qualifier(owner) == "String" => {
                arg.kind = ExprKind::Call {
                    callee: self.string_helper(owner, "string_as_slice"),
                    args: vec![super::take_expr(arg)],
                    type_args: Vec::new(),
                };
                "push_str"
            }
            _ => return None,
        })
    }

    fn output_type(&self, value: &mut Expr, env: &LocalTypes, depth: usize) -> Option<Type> {
        if depth < OUTPUT_DEPTH {
            if let ExprKind::EnumVariant {
                payload: Some(inner),
                type_args,
                ..
            } = &mut value.kind
            {
                if type_args.is_empty() {
                    self.output_type(inner, env, depth + 1);
                }
            }
        }
        self.infer_subject_ty(value, env)
    }

    pub(super) fn output_argument(
        &self,
        arg: &mut Expr,
        site: &super::CallSite,
        builder: Option<(&Expr, &Type)>,
    ) -> Result<(), String> {
        let Some(ty) = self.output_type(arg, site.env, 1) else {
            return Ok(());
        };
        self.output_value(arg, ty, site, builder, 1)
    }

    fn output_value(
        &self,
        arg: &mut Expr,
        ty: Type,
        site: &super::CallSite,
        builder: Option<(&Expr, &Type)>,
        depth: usize,
    ) -> Result<(), String> {
        let span = arg.span;
        let printable = |t: &Type| {
            (t.is_integer() && *t != Type::Usize)
                || t.is_float()
                || *t == Type::Bool
                || matches!(t, Type::Slice(elem) if **elem == Type::U8)
                || matches!(t, Type::Struct(name) if strip_qualifier(name) == "String")
        };
        if printable(&ty) || matches!(ty, Type::Infer | Type::TypeParam(_) | Type::Usize) {
            return Ok(());
        }
        let fail = |hint: &str| {
            super::stored::error(
                span,
                &format!("E_TYPE_MISMATCH: cannot format {}; {hint}", ty.display()),
            )
        };
        let generic = "print a scalar, String or Slice<u8> field instead";
        let Type::Generic { name, args } = &ty else {
            if builder.is_none()
                && matches!(&ty, Type::Enum(name) if self.lookup_enum(name).is_some_and(|decl| !decl.has_payloads()))
            {
                return Ok(());
            }
            return Err(fail(generic));
        };
        let tags = match (strip_qualifier(name), args.len()) {
            ("Option", 1) => ["Some", "None"],
            ("Result", 2) => ["Ok", "Err"],
            _ => return Err(fail(generic)),
        };
        if !self
            .lookup_enum(name)
            .is_some_and(|d| d.crate_name == "std-core")
        {
            return Err(fail(generic));
        }
        if depth > OUTPUT_DEPTH {
            return Err(fail("format at most four nested Option or Result values"));
        }
        if !args.iter().all(|t| {
            printable(t)
                || matches!(t, Type::Generic { .. })
                || (args.len() == 2 && *t == Type::Unit)
        }) {
            return Err(fail(if args.len() == 1 {
                "use `if let .Some(x) = opt` to print a field of x"
            } else {
                "use `match` on Ok and Err to print a payload field"
            }));
        }
        let expr = |kind| Expr { kind, span };
        let text = |s: &str| expr(ExprKind::Str(s.into()));
        let stmt = |e| Stmt {
            kind: StmtKind::Expr(e),
            span,
        };
        let emit = |mut value: Expr, payload: &Type| -> Result<Stmt, String> {
            let method = self
                .output_scalar(&mut value, payload)
                .ok_or_else(|| fail(generic))?;
            if builder.is_none() && *payload == Type::Bool {
                value = expr(ExprKind::MatchExpr {
                    scrutinee: Box::new(value),
                    arms: super::bool_if_arms(
                        vec![stmt(text("true"))],
                        vec![stmt(text("false"))],
                        span,
                    ),
                });
            }
            let (callee, args) = if let Some((recv, owner)) = builder {
                let callee = self
                    .lookup_impl_method(Some(owner), method, site.crate_name, span)?
                    .ok_or_else(|| fail(generic))?;
                (callee, vec![recv.clone(), value])
            } else {
                ("io.print".into(), vec![value])
            };
            Ok(stmt(expr(ExprKind::Call {
                callee,
                args,
                type_args: vec![],
            })))
        };
        let mut arms = Vec::new();
        for (i, tag) in tags.into_iter().enumerate() {
            let mut body = Vec::new();
            let binding = if let Some(payload) = args.get(i) {
                let bind = format!("$output_value_{depth}");
                let bytes = Type::Slice(Box::new(Type::U8));
                body.push(emit(text(&format!("{tag}(")), &bytes)?);
                let mut value = expr(ExprKind::Var(bind.clone()));
                if matches!(payload, Type::Generic { .. }) {
                    self.output_value(&mut value, payload.clone(), site, builder, depth + 1)?;
                    body.push(emit(value, &bytes)?);
                } else if *payload != Type::Unit {
                    body.push(emit(value, payload)?);
                }
                body.push(stmt(text(")")));
                Some(bind)
            } else {
                body.push(stmt(text(tag)));
                None
            };
            arms.push(MatchArm {
                origin: Default::default(),
                inout: false,
                pattern: Some(expr(ExprKind::EnumVariant {
                    enum_name: name.clone(),
                    variant: tag.into(),
                    payload: None,
                    type_args: vec![],
                })),
                binding,
                body,
            });
        }
        let value = super::take_expr(arg);
        if depth > 1 {
            arg.kind = ExprKind::MatchExpr {
                scrutinee: Box::new(value),
                arms,
            };
            return Ok(());
        }
        let subject = "$output_subject".to_string();
        let ownership = if is_place_expr(&value) {
            Ownership::View
        } else {
            Ownership::Own
        };
        let body = vec![
            Stmt {
                span,
                kind: StmtKind::Let {
                    name: subject.clone(),
                    ownership,
                    ty,
                    refinement: None,
                    value,
                },
            },
            stmt(expr(ExprKind::MatchExpr {
                scrutinee: Box::new(expr(ExprKind::Var(subject))),
                arms,
            })),
        ];
        arg.kind = ExprKind::MatchExpr {
            scrutinee: Box::new(expr(ExprKind::Bool(true))),
            arms: vec![MatchArm {
                origin: Default::default(),
                inout: false,
                pattern: None,
                binding: None,
                body,
            }],
        };
        Ok(())
    }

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
