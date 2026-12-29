use super::*;

impl Parser {
    pub(super) fn parse_block(&mut self) -> Result<Vec<Stmt>, String> {
        let lbrace = self.expect(TokenKind::LBrace)?;
        let body_start = self.pos;
        self.enter_stmt_depth(lbrace.span)?;
        let outer_move = self.move_bound;
        self.local_scopes.push(HashSet::new());
        let res = (|| {
            let mut stmts = Vec::new();
            while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
                let parsed = self.parse_stmts()?;
                for s in &parsed {
                    if let StmtKind::GhostLet {
                        name,
                        update: false,
                        ..
                    }
                    | StmtKind::Let { name, .. }
                    | StmtKind::LetMatch { name, .. } = &s.kind
                    {
                        if name == "move" {
                            self.move_bound = true;
                        }
                        self.bind_local(name);
                    }
                }
                stmts.extend(parsed);
                while self.peek().kind == TokenKind::Semi {
                    self.advance();
                }
            }
            let flat_eof = self.peek().kind == TokenKind::Eof
                && !self.tokens[body_start..self.pos]
                    .iter()
                    .any(|token| token.kind == TokenKind::LBrace);
            self.expect_close(TokenKind::RBrace, flat_eof)?;
            Ok(stmts)
        })();
        self.local_scopes.pop();
        self.move_bound = outer_move;
        self.leave_stmt_depth();
        res
    }

    fn infer_expr_type(&self, value: &Expr) -> Type {
        let is_int_literal = |e: &Expr| match &e.kind {
            ExprKind::Int(_) => true,
            ExprKind::UnOp(UnOp::Neg, inner) => matches!(inner.kind, ExprKind::Int(_)),
            _ => false,
        };
        let nominal = |name: &str, type_args: &[Type], ty: fn(String) -> Type| {
            let last = name.rsplit("::").next().unwrap_or(name);
            if !type_args.is_empty() {
                Type::Generic {
                    name: name.to_string(),
                    args: copy_types(type_args),
                }
            } else if self.generic_types.contains(last)
                || tuple_arity(name).is_some()
                || name.is_empty()
            {
                Type::Infer
            } else {
                ty(name.to_string())
            }
        };
        let int = || Box::new(Type::I64);
        match &value.kind {
            ExprKind::Bool(_) => Type::Bool,
            ExprKind::Unit => Type::Unit,
            ExprKind::ArrayLit(elems) if elems.iter().all(is_int_literal) => {
                Type::Array(int(), elems.len())
            }
            ExprKind::ArrayRepeat(elem, n) if is_int_literal(elem) => Type::Array(int(), *n),
            ExprKind::ArrayRepeatConst(elem, name) if is_int_literal(elem) => {
                Type::NamedArray(int(), name.clone())
            }
            ExprKind::StructLit {
                name, type_args, ..
            } => nominal(name, type_args, Type::Struct),
            ExprKind::EnumVariant {
                enum_name,
                type_args,
                ..
            } => nominal(enum_name, type_args, Type::Enum),
            ExprKind::NewResource { name, state } => Type::Resource {
                name: name.clone(),
                state: state.clone(),
            },
            ExprKind::Call { callee, .. } => match callee.as_str() {
                "fs.open" => Type::Enum("FileResult".to_string()),
                "net.tcp_listen" => Type::Enum("TcpListenerResult".to_string()),
                "net.tcp_accept" | "net.tcp_connect" => Type::Enum("TcpStreamResult".to_string()),
                "thread.spawn" => Type::Resource {
                    name: "Thread".to_string(),
                    state: "Running".to_string(),
                },
                "os.env" => Type::Slice(Box::new(Type::U8)),
                _ => Type::Infer,
            },
            _ => Type::Infer,
        }
    }

    fn variant_pattern_ahead(&self) -> bool {
        let TokenKind::Ident(name) = &self.peek().kind else {
            return false;
        };
        match self.kind_at(self.pos + 1) {
            Some(TokenKind::LParen) if starts_with_ascii_upper(name) => return true,
            Some(TokenKind::LParen | TokenKind::If | TokenKind::FatArrow | TokenKind::Pipe) => {}
            _ => return false,
        }
        name != "_"
            && !self.module_const_names.contains(name)
            && !self.local_const_exprs.contains_key(name)
            && self
                .variant_names
                .values()
                .any(|variants| variants.contains(name))
    }

    pub(super) fn parse_match_pattern(&mut self) -> Result<Option<Expr>, String> {
        let dotted = self.peek().kind == TokenKind::Dot;
        if dotted || self.variant_pattern_ahead() {
            let start_span = self.peek().span;
            if dotted {
                self.advance();
            }
            let (variant, _) = self.expect_ident()?;
            return Ok(Some(Expr {
                kind: ExprKind::EnumVariant {
                    enum_name: String::new(),
                    variant,
                    payload: None,
                    type_args: Vec::new(),
                },
                span: start_span,
            }));
        }
        if let TokenKind::Ident(ref s) = self.peek().kind {
            if s == "_" {
                self.advance();
                return Ok(None);
            }
            if matches!(
                self.peek_next().map(|t| &t.kind),
                Some(TokenKind::ColonColon | TokenKind::LBrace)
            ) || (self.kind_at(self.pos + 1) == Some(&TokenKind::Lt)
                && self
                    .generic_args_end(self.pos + 1)
                    .is_some_and(|(end, ..)| {
                        matches!(
                            self.kind_at(end),
                            Some(TokenKind::ColonColon | TokenKind::LBrace)
                        )
                    }))
            {
                let (first, span) = self.expect_ident()?;
                let (mut segments, type_args, generic_at) = self.parse_path_head(first)?;
                if self.peek().kind == TokenKind::LBrace {
                    if !type_args.is_empty() && generic_at != segments.len() {
                        return Err(self
                            .pattern_error(span, "misplaced generic arguments in struct pattern"));
                    }
                    return self
                        .record_pattern(segments.join("::"), type_args, span)
                        .map(Some);
                }
                if segments.len() < 2 || (!type_args.is_empty() && segments.len() != generic_at + 1)
                {
                    return Err(self.pattern_error(
                        span,
                        "expected one variant name after generic arguments in pattern",
                    ));
                }
                let variant = segments.pop().unwrap();
                return Ok(Some(Expr {
                    kind: ExprKind::EnumVariant {
                        enum_name: segments.join("::"),
                        variant,
                        payload: None,
                        type_args,
                    },
                    span,
                }));
            }
        }
        self.parse_pattern_expr().map(Some)
    }

    fn match_inout(&mut self) -> bool {
        if self.peek_contextual("inout")
            && matches!(self.peek_next().map(|t| &t.kind), Some(TokenKind::Ident(_)))
        {
            self.advance();
            true
        } else {
            false
        }
    }

    pub(super) fn parse_match_expr_arms(
        &mut self,
    ) -> Result<(Expr, Vec<MatchArm>, Option<Type>), String> {
        let keyword = self.expect(TokenKind::Match)?;
        let inout = self.match_inout();
        let mut scrutinee = self.parse_value_subject(keyword)?;
        let mut first_ty = None;
        let arms = self.match_arms(&mut scrutinee, inout, true, |parser| {
            parser.parse_value_arm(&mut first_ty)
        })?;
        Ok((scrutinee, arms, first_ty))
    }

    fn parse_value_arm(&mut self, first_ty: &mut Option<Type>) -> Result<Vec<Stmt>, String> {
        let mut block = if self.peek().kind == TokenKind::LBrace {
            self.parse_block()?
        } else if matches!(
            self.peek().kind,
            TokenKind::Let
                | TokenKind::While
                | TokenKind::For
                | TokenKind::Break
                | TokenKind::Continue
                | TokenKind::Transition
                | TokenKind::Consume
        ) || (self.peek().kind == TokenKind::Ret && !self.in_postcondition)
        {
            let keyword = self.advance();
            self.record_failure(keyword.span);
            let error = expected_expression(keyword.span, keyword.kind);
            return Err(format!(
                "{error}. wrap match-arm statements in braces, e.g. `=> {{ ret ...; }}`"
            ));
        } else {
            let e = self.parse_expr_allow_struct()?;
            vec![Stmt {
                span: e.span,
                kind: StmtKind::Expr(e),
            }]
        };
        promote_tail_value_stmt(&mut block);
        if let Some(Stmt {
            kind: StmtKind::Expr(e),
            span,
        }) = block.last_mut()
        {
            *span = e.span;
            first_ty.get_or_insert_with(|| self.infer_expr_type(e));
        }
        Ok(block)
    }

    fn parse_stmts(&mut self) -> Result<Vec<Stmt>, String> {
        let span = self.peek().span;
        let parse: fn(&mut Self, Span) -> Result<Vec<Stmt>, String> = match self.peek().kind {
            TokenKind::Ident(ref name)
                if name == "return"
                    && (self.starts_expression(self.pos + 1)
                        || matches!(
                            self.kind_at(self.pos + 1),
                            Some(TokenKind::Semi | TokenKind::Pipe | TokenKind::OrOr)
                        )) =>
            {
                return Err(self.syntax_error("use `ret` instead of `return` in WORD"));
            }
            TokenKind::Ident(ref name)
                if name == "ghost"
                    && matches!(
                        self.peek_next().map(|t| &t.kind),
                        Some(TokenKind::Let | TokenKind::Ident(_))
                    ) =>
            {
                Self::parse_ghost
            }
            TokenKind::Let => Self::parse_let,
            TokenKind::If => Self::parse_if_stmt,
            TokenKind::Match => Self::parse_match_stmt,
            TokenKind::While => Self::parse_while,
            TokenKind::For => Self::parse_for,
            TokenKind::Break | TokenKind::Continue => Self::parse_loop_exit,
            TokenKind::Ret if !self.in_postcondition => Self::parse_return,
            TokenKind::Transition => Self::parse_transition,
            TokenKind::Consume => Self::parse_consume,
            TokenKind::Ident(_) => Self::parse_place_stmt,
            _ => Self::parse_expr_stmt,
        };
        self.start_node();
        let mut stmts = parse(self, span)?;
        if self.has_control_postfix()
            && matches!(
                stmts.as_slice(),
                [Stmt {
                    kind: StmtKind::If { .. } | StmtKind::Match { .. },
                    ..
                }]
            )
        {
            promote_tail_value_stmt(&mut stmts);
            if let StmtKind::Expr(value) = &mut stmts[0].kind {
                let expr = std::mem::replace(
                    value,
                    Expr {
                        kind: ExprKind::Unit,
                        span,
                    },
                );
                *value = self.parse_control_tail(expr)?;
            }
        }
        if let Some(t) = &mut self.tracking {
            t.finish_statement(self.pos, span);
        }
        Ok(stmts)
    }

    fn parse_ghost(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        let update = self.peek().kind != TokenKind::Let;
        if !update {
            self.advance();
        }
        let (mut name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        let ty = if update {
            while self.peek().kind == TokenKind::Dot {
                self.advance();
                let (field, at) = self.expect_ident()?;
                reject_reserved_ident(&field, at)?;
                name.push('.');
                name.push_str(&field);
            }
            Type::Infer
        } else if self.peek().kind == TokenKind::Eq {
            Type::Infer
        } else {
            self.expect(TokenKind::Colon)?;
            self.parse_proof_type("ghost binding")?
        };
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        if !update && ty == Type::Infer && !matches!(value.kind, ExprKind::Call { .. }) {
            self.record_failure(nspan);
            return Err(format!(
                "line {}:{}: a ghost binding needs a type annotation or a call initializer",
                nspan.line, nspan.col
            ));
        }
        Ok(vec![Stmt {
            kind: StmtKind::GhostLet {
                name,
                ty,
                value,
                update,
            },
            span,
        }])
    }

    fn parse_let(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        if self.peek_contextual("mut")
            && matches!(
                self.kind_at(self.pos + 1),
                Some(TokenKind::Ident(_) | TokenKind::LParen)
            )
        {
            return Err(self.syntax_error(
                "WORD bindings are reassignable by default; write `let name = ...;` without `mut`",
            ));
        }
        let ownership = self.parameter_mode(true);
        if self.peek().kind == TokenKind::LParen || self.record_ahead() {
            return self.unpack_let(span, ownership);
        }
        let (name, nspan) = self.expect_ident()?;
        reject_reserved_ident(&name, nspan)?;
        let (explicit_ty, refinement) = if self.peek().kind == TokenKind::Colon {
            self.advance();
            let (t, r) = self.parse_type_with_opt_refinement(Subject::Binding(()))?;
            (Some(t), r)
        } else {
            (None, None)
        };
        self.expect(TokenKind::Eq)?;

        let value = if self.peek().kind == TokenKind::Match {
            let start = self.peek().span;
            let (scrutinee, arms, first_ty) = self.parse_match_expr_arms()?;
            if !self.has_control_postfix() {
                let ty = explicit_ty.unwrap_or_else(|| first_ty.unwrap_or(Type::Infer));
                let ownership = if ty.is_linear() && ownership == Ownership::Copy {
                    Ownership::Own
                } else {
                    ownership
                };
                return Ok(vec![Stmt {
                    kind: StmtKind::LetMatch {
                        name,
                        ownership,
                        ty,
                        refinement,
                        scrutinee,
                        arms,
                    },
                    span,
                }]);
            }
            self.parse_control_tail(Expr {
                kind: ExprKind::MatchExpr {
                    scrutinee: Box::new(scrutinee),
                    arms,
                },
                span: start,
            })?
        } else {
            self.parse_expr()?
        };
        let ty = explicit_ty.unwrap_or_else(|| self.infer_expr_type(&value));
        self.check_literal_type(&value, &ty)?;
        let eff_own = if ty.is_linear() && ownership == Ownership::Copy {
            Ownership::Own
        } else {
            ownership
        };
        Ok(vec![Stmt {
            kind: StmtKind::Let {
                name,
                ownership: eff_own,
                ty,
                refinement,
                value,
            },
            span,
        }])
    }

    fn parse_if_stmt(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        if self.peek().kind == TokenKind::Let {
            let (scrutinee, arms) = self.if_let(false)?;
            return Ok(vec![Stmt {
                span,
                kind: StmtKind::Match { scrutinee, arms },
            }]);
        }
        let cond = self.parse_expr_no_struct()?;
        let then_body = self.parse_block()?;
        let else_body = self.else_block()?;
        Ok(vec![Stmt {
            kind: StmtKind::If {
                cond,
                then_body,
                else_body,
            },
            span,
        }])
    }

    pub(super) fn else_block(&mut self) -> Result<Vec<Stmt>, String> {
        if self.peek().kind == TokenKind::Else {
            self.advance();
            if self.peek().kind == TokenKind::If {
                let if_span = self.peek().span;
                self.enter_depth(if_span)?;
                let r = self.parse_stmts();
                self.leave_depth();
                r
            } else {
                self.parse_block()
            }
        } else {
            Ok(Vec::new())
        }
    }

    fn parse_match_stmt(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        let inout = self.match_inout();
        let mut scrutinee = self.parse_expr_no_struct()?;
        let arms = self.match_arms(&mut scrutinee, inout, false, |parser| {
            if parser.peek().kind == TokenKind::LBrace {
                return parser.parse_block();
            }
            parser.enter_stmt_depth(span)?;
            let res = parser.parse_stmts();
            parser.leave_stmt_depth();
            let stmts = res?;
            parser.eat_optional_semi();
            Ok(stmts)
        })?;
        Ok(vec![Stmt {
            kind: StmtKind::Match { scrutinee, arms },
            span,
        }])
    }

    fn parse_while(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        if self.peek().kind == TokenKind::Let {
            return self.while_let(span);
        }
        let cond = self.parse_expr_no_struct()?;
        let (invariants, decreases) = self.loop_clauses()?;
        let body = self.parse_block()?;
        Ok(vec![Stmt {
            kind: StmtKind::While {
                test_prefix: Vec::new(),
                cond,
                invariants,
                decreases,
                body,
            },
            span,
        }])
    }

    pub(super) fn loop_clauses(&mut self) -> Result<(Vec<Expr>, Option<Expr>), String> {
        let mut invariants = Vec::new();
        let mut decreases = None;
        loop {
            match self.peek().kind {
                TokenKind::Inv => {
                    self.advance();
                    invariants.push(self.parse_expr_no_struct()?);
                }
                TokenKind::Dec => {
                    let dec = self.advance().span;
                    if decreases.is_some() {
                        self.record_failure(dec);
                        return Err(format!(
                            "line {}:{}: E_DUPLICATE_DEC: duplicate `dec` clause on `while` loop",
                            dec.line, dec.col
                        ));
                    }
                    decreases = Some(self.parse_expr_no_struct()?);
                }
                _ => break,
            }
        }
        Ok((invariants, decreases))
    }

    fn parse_for(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        let pair = self.peek().kind == TokenKind::LParen;
        if pair {
            self.advance();
        }
        let (var_name, var_span) = self.expect_ident()?;
        reject_reserved_ident(&var_name, var_span)?;
        let second = if pair {
            self.expect(TokenKind::Comma)?;
            let (name, at) = self.expect_ident()?;
            reject_reserved_ident(&name, at)?;
            if name != "_" && name == var_name {
                return Err(self.pattern_error(at, &format!("duplicate binding '{name}'")));
            }
            self.expect(TokenKind::RParen)?;
            Some((name, at))
        } else {
            None
        };
        self.expect(TokenKind::In)?;
        let start = self.parse_expr_no_struct()?;
        let range = if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
            if pair {
                return Err(self.pattern_error(
                    self.peek().span,
                    "cannot destructure a range into a key-value pair",
                ));
            }
            let inclusive = self.advance().kind == TokenKind::DotDotEq;
            Some((self.parse_expr_no_struct()?, inclusive))
        } else {
            None
        };
        let mut invariants = Vec::new();
        while self.peek().kind == TokenKind::Inv {
            self.advance();
            invariants.push(self.parse_expr_no_struct()?);
        }

        let id = self.desugar_counter;
        self.desugar_counter += 1;
        let loop_locals = std::iter::once(var_name.clone())
            .chain(second.as_ref().map(|(name, _)| name.clone()))
            .filter(|name| name != "_");
        let body = self.with_local_bindings(loop_locals, Self::parse_block)?;
        let f = ForLoop {
            var: var_name,
            var_span,
            invariants,
            body,
            id,
            enclosing: self.stmt_depth + 2,
            span,
        };
        let tracking = self.tracking.as_deref_mut();
        Ok(match range {
            Some((end, inclusive)) => crate::for_loop::lower(f, start, end, inclusive, tracking),
            None => crate::for_loop::lower_items(f, start, second, tracking),
        })
    }

    fn parse_loop_exit(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        let kind = if self.advance().kind == TokenKind::Break {
            StmtKind::Break
        } else {
            StmtKind::Continue
        };
        Ok(vec![Stmt { kind, span }])
    }

    fn parse_return(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        let val = if self.peek().kind == TokenKind::Match {
            let start = self.peek().span;
            let (scrutinee, mut arms, _) = self.parse_match_expr_arms()?;
            if !self.has_control_postfix() && !arms.iter().any(MatchArm::needs_pattern_compilation)
            {
                for arm in &mut arms {
                    if let Some(Stmt {
                        kind: StmtKind::Expr(e),
                        span,
                    }) = arm.body.pop_if(|s| matches!(s.kind, StmtKind::Expr(_)))
                    {
                        arm.body.push(Stmt {
                            kind: StmtKind::Return(e),
                            span,
                        });
                    }
                }
                return Ok(vec![Stmt {
                    kind: StmtKind::Match { scrutinee, arms },
                    span,
                }]);
            }
            self.parse_control_tail(Expr {
                kind: ExprKind::MatchExpr {
                    scrutinee: Box::new(scrutinee),
                    arms,
                },
                span: start,
            })?
        } else if self.peek().kind == TokenKind::RBrace
            || self.peek().kind == TokenKind::Comma
            || self.peek().kind == TokenKind::Semi
        {
            Expr {
                kind: ExprKind::Unit,
                span,
            }
        } else {
            self.parse_expr()?
        };
        if let Some(ty) = self.integer_return.clone() {
            self.check_literal_type(&val, &ty)?;
        }
        Ok(vec![Stmt {
            kind: StmtKind::Return(val),
            span,
        }])
    }

    fn parse_transition(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        let (var, _) = self.expect_ident()?;
        self.expect(TokenKind::Arrow)?;
        let (new_state, _) = self.expect_ident()?;
        Ok(vec![Stmt {
            kind: StmtKind::Transition { var, new_state },
            span,
        }])
    }

    fn parse_consume(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        self.advance();
        let (var, _) = self.expect_ident()?;
        Ok(vec![Stmt {
            kind: StmtKind::Consume { var },
            span,
        }])
    }

    fn assignment_fields(&mut self, prefix: usize) -> Result<Option<Vec<String>>, String> {
        let saved = self.pos;
        let mut fields = Vec::new();
        while self.peek().kind == TokenKind::Dot {
            let at = self.advance().span;
            self.check_chain(prefix + fields.len() + 1, "postfix expression", at)?;
            fields.push(self.field_name()?.0);
        }
        if self.peek().kind == TokenKind::Eq {
            self.advance();
            Ok(Some(fields))
        } else {
            self.pos = saved;
            Ok(None)
        }
    }

    fn parse_place_stmt(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        let TokenKind::Ident(name) = self.peek().kind.clone() else {
            return self.parse_expr_stmt(span);
        };
        reject_reserved_ident(&name, span)?;
        match self.peek_next().map(|t| &t.kind) {
            Some(TokenKind::Eq | TokenKind::Dot) => {
                let saved = self.pos;
                self.advance();
                if let Some(fields) = self.assignment_fields(0)? {
                    let value = self.parse_expr()?;
                    let kind = if fields.is_empty() {
                        StmtKind::Assign { name, value }
                    } else {
                        StmtKind::FieldAssign {
                            target: name,
                            fields,
                            value,
                        }
                    };
                    return Ok(vec![Stmt { kind, span }]);
                }
                self.pos = saved;
            }
            Some(TokenKind::LBracket) => return self.parse_index_stmt(name, span),
            _ => {}
        }
        let target = self.parse_expr()?;
        self.finish_place_stmt(target, span)
    }

    fn finish_place_stmt(&mut self, mut target: Expr, span: Span) -> Result<Vec<Stmt>, String> {
        use super::operators::Infix;
        let op = match self.peek().kind {
            TokenKind::WrapAddEq => Some(Infix::Wrapping("wrapping_add")),
            TokenKind::WrapSubEq => Some(Infix::Wrapping("wrapping_sub")),
            TokenKind::WrapMulEq => Some(Infix::Wrapping("wrapping_mul")),
            TokenKind::PlusEq => Some(Infix::Binary(BinOp::Add)),
            TokenKind::MinusEq => Some(Infix::Binary(BinOp::Sub)),
            TokenKind::StarEq => Some(Infix::Binary(BinOp::Mul)),
            TokenKind::SlashEq => Some(Infix::Binary(BinOp::Div)),
            TokenKind::PercentEq => Some(Infix::Binary(BinOp::Mod)),
            TokenKind::Eq => None,
            _ => {
                return Ok(vec![Stmt {
                    kind: StmtKind::Expr(target),
                    span,
                }])
            }
        };
        let mut root = &target;
        while let ExprKind::FieldAccess(base, _) | ExprKind::Index(base, _) = &root.kind {
            root = base;
        }
        let projected_field = op.is_none()
            && matches!(target.kind, ExprKind::FieldAccess(..))
            && matches!(&root.kind, ExprKind::MethodCall { args, .. } if args.len() == 1);
        if !projected_field && !matches!(root.kind, ExprKind::Var(_)) {
            self.record_failure(root.span);
            return Err(format!(
                "line {}:{}: invalid assignment target",
                root.span.line, root.span.col
            ));
        }
        let operator = self.advance().span;
        let rhs = self.parse_expr()?;
        let mut out = Vec::new();
        let kind = if let Some(op) = op {
            self.capture_indices(&mut target, &mut out);
            let value = op.lower(self, copy_expr(&target), rhs, operator);
            let mut base = &target;
            let mut fields = Vec::new();
            while let ExprKind::FieldAccess(inner, field) = &base.kind {
                fields.push(field.clone());
                base = inner;
            }
            fields.reverse();
            match &base.kind {
                ExprKind::Var(name) if fields.is_empty() => StmtKind::Assign {
                    name: name.clone(),
                    value,
                },
                ExprKind::Var(name) => StmtKind::FieldAssign {
                    target: name.clone(),
                    fields,
                    value,
                },
                ExprKind::Index(array, index) if matches!(array.kind, ExprKind::Var(_)) => {
                    let ExprKind::Var(name) = &array.kind else {
                        unreachable!()
                    };
                    StmtKind::IndexAssign {
                        array: name.clone(),
                        index: copy_expr(index),
                        fields,
                        value,
                    }
                }
                _ => StmtKind::PlaceAssign { target, value },
            }
        } else {
            StmtKind::PlaceAssign { target, value: rhs }
        };
        out.push(Stmt { kind, span });
        Ok(out)
    }

    fn capture_indices(&mut self, place: &mut Expr, out: &mut Vec<Stmt>) {
        match &mut place.kind {
            ExprKind::FieldAccess(base, _) => self.capture_indices(base, out),
            ExprKind::Index(base, index) => {
                self.capture_indices(base, out);
                if index.pattern_integer().is_none() {
                    let name = self.fresh_local("index");
                    let span = index.span;
                    let value = std::mem::replace(
                        index.as_mut(),
                        Expr {
                            kind: ExprKind::Var(name.clone()),
                            span,
                        },
                    );
                    out.push(Stmt {
                        span,
                        kind: StmtKind::Let {
                            name,
                            ownership: Ownership::Copy,
                            ty: Type::Infer,
                            refinement: None,
                            value,
                        },
                    });
                }
            }
            _ => {}
        }
    }

    fn parse_expr_stmt(&mut self, span: Span) -> Result<Vec<Stmt>, String> {
        let e = self.parse_expr()?;
        Ok(vec![Stmt {
            kind: StmtKind::Expr(e),
            span,
        }])
    }

    #[inline(never)]
    fn parse_index_stmt(&mut self, name: String, span: Span) -> Result<Vec<Stmt>, String> {
        let origin = self.operand();
        self.advance();
        let siblings = std::mem::take(&mut self.expr_height);
        let bracket = self.advance().span;
        let index = self.parse_expr_allow_struct()?;
        self.expect(TokenKind::RBracket)?;
        let stmts = if let Some(fields) = self.assignment_fields(1)? {
            let value = self.parse_expr()?;
            vec![Stmt {
                kind: StmtKind::IndexAssign {
                    fields,
                    array: name,
                    index,
                    value,
                },
                span,
            }]
        } else {
            if matches!(name.as_str(), "iface" | "impl" | "drop" | "extern") {
                self.record_failure(span);
                return Err(expected_expression(span, TokenKind::Ident(name)));
            }
            self.expr_height.has_child = true;
            self.expr_height.extend(1, 1, bracket)?;
            let base = Expr {
                kind: ExprKind::Var(name),
                span,
            };
            let place = Expr {
                kind: ExprKind::Index(Box::new(base), Box::new(index)),
                span: bracket,
            };
            let place = self.parse_postfix_tail(place, 1)?;
            let left = self.parse_cast_tail(place)?;
            let left = self.parse_binop_tail(left, origin)?;
            let target = self.parse_implies_tail(left)?;
            self.finish_place_stmt(target, span)?
        };
        self.expr_height.merge(siblings);
        Ok(stmts)
    }
}

fn block_always_diverges(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match &s.kind {
            StmtKind::Return(_) | StmtKind::Break | StmtKind::Continue => return true,
            StmtKind::If {
                then_body,
                else_body,
                ..
            } if !else_body.is_empty() => {
                if block_always_diverges(then_body) && block_always_diverges(else_body) {
                    return true;
                }
            }
            StmtKind::Match { arms, .. }
                if !arms.is_empty() && arms.iter().all(|a| block_always_diverges(&a.body)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

pub(super) fn block_produces_value_or_diverges(stmts: &[Stmt]) -> bool {
    if block_always_diverges(stmts) {
        return true;
    }
    matches!(stmts.last().map(|s| &s.kind), Some(StmtKind::Expr(_)))
}

pub(super) fn promote_tail_value_stmt(stmts: &mut [Stmt]) {
    let Some(last) = stmts.last_mut() else {
        return;
    };
    let span = last.span;
    match &mut last.kind {
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } if !else_body.is_empty() => {
            promote_tail_value_stmt(then_body);
            promote_tail_value_stmt(else_body);
            let has_val = |b: &[Stmt]| matches!(b.last().map(|s| &s.kind), Some(StmtKind::Expr(_)));
            if block_produces_value_or_diverges(then_body)
                && block_produces_value_or_diverges(else_body)
                && (has_val(then_body) || has_val(else_body))
            {
                let c = std::mem::replace(
                    cond,
                    Expr {
                        kind: ExprKind::Unit,
                        span,
                    },
                );
                let t = std::mem::take(then_body);
                let e = std::mem::take(else_body);
                last.kind = StmtKind::Expr(Expr {
                    kind: ExprKind::IfExpr {
                        cond: Box::new(c),
                        then_body: t,
                        else_body: e,
                    },
                    span,
                });
            }
        }
        StmtKind::Match { scrutinee, arms } => {
            for a in arms.iter_mut() {
                promote_tail_value_stmt(&mut a.body);
            }
            let has_val = |b: &[Stmt]| matches!(b.last().map(|s| &s.kind), Some(StmtKind::Expr(_)));
            if !arms.is_empty()
                && arms
                    .iter()
                    .all(|a| block_produces_value_or_diverges(&a.body))
                && arms.iter().any(|a| has_val(&a.body))
            {
                let s = std::mem::replace(
                    scrutinee,
                    Expr {
                        kind: ExprKind::Unit,
                        span,
                    },
                );
                let a = std::mem::take(arms);
                last.kind = StmtKind::Expr(Expr {
                    kind: ExprKind::MatchExpr {
                        scrutinee: Box::new(s),
                        arms: a,
                    },
                    span,
                });
            }
        }
        _ => {}
    }
}
