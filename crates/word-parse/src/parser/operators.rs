use super::*;

#[derive(Clone, Copy, PartialEq)]
enum ExprMode {
    Normal,
    Complete,
    Pattern,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Infix {
    Binary(BinOp),
    Wrapping(&'static str),
    Coalesce,
}

impl Infix {
    pub(super) fn lower(self, parser: &mut Parser, left: Expr, right: Expr, span: Span) -> Expr {
        let kind = match self {
            Self::Binary(op) => ExprKind::BinOp(op, Box::new(left), Box::new(right)),
            Self::Wrapping(callee) => ExprKind::Call {
                callee: callee.into(),
                args: vec![left, right],
                type_args: Vec::new(),
            },
            Self::Coalesce => {
                let name = parser.internal_name("coalesce");
                let arm = |variant: &str, binding, value| MatchArm {
                    origin: Default::default(),
                    inout: false,
                    pattern: Some(Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name: String::new(),
                            variant: variant.into(),
                            payload: None,
                            type_args: Vec::new(),
                        },
                        span,
                    }),
                    binding,
                    body: vec![Stmt {
                        kind: StmtKind::Expr(value),
                        span,
                    }],
                };
                let payload = Expr {
                    kind: ExprKind::Var(name.clone()),
                    span,
                };
                ExprKind::MatchExpr {
                    scrutinee: Box::new(left),
                    arms: vec![arm("Some", Some(name), payload), arm("None", None, right)],
                }
            }
        };
        Expr { kind, span }
    }
}

struct PendingOp {
    left: Expr,
    origin: Option<Operand>,
    op: Infix,
    prec: u8,
    height: ExprHeight,
    span: Span,
}

impl Parser {
    pub(super) fn parse_expr_no_struct(&mut self) -> Result<Expr, String> {
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = false;
        let res = self.parse_expr();
        self.allow_struct_lit = prev;
        res
    }

    pub(super) fn parse_expr_allow_struct(&mut self) -> Result<Expr, String> {
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = true;
        let res = self.parse_expr();
        self.allow_struct_lit = prev;
        res
    }

    pub fn parse_expr(&mut self) -> Result<Expr, String> {
        self.parse_expr_mode(ExprMode::Normal)
    }

    pub fn parse_complete_expr(&mut self) -> Result<Expr, String> {
        self.reject_reserved_tokens()?;
        self.parse_expr_mode(ExprMode::Complete)
    }

    pub(super) fn parse_pattern_expr(&mut self) -> Result<Expr, String> {
        let prev = std::mem::replace(&mut self.allow_struct_lit, false);
        let result = self.parse_expr_mode(ExprMode::Pattern);
        self.allow_struct_lit = prev;
        result
    }

    fn parse_expr_mode(&mut self, mode: ExprMode) -> Result<Expr, String> {
        let root = self.tracking.as_deref().and_then(Tracking::root);
        let siblings = std::mem::take(&mut self.expr_height);
        self.start_node();
        let result = self.parse_expr_inner(mode).and_then(|expr| {
            if mode == ExprMode::Complete {
                self.expect(TokenKind::Eof)?;
            }
            Ok(expr)
        });
        if result.is_err() {
            self.expr_height = siblings;
        } else {
            self.expr_height.merge(siblings);
            self.finish_node();
        }
        if let (Some(t), Some(start)) = (&mut self.tracking, root) {
            t.complete(start, result.is_ok());
        }
        result
    }

    fn parse_expr_inner(&mut self, mode: ExprMode) -> Result<Expr, String> {
        let left = self.parse_binop(mode)?;
        if mode == ExprMode::Pattern {
            Ok(left)
        } else {
            self.parse_implies_tail(left)
        }
    }

    fn long_implies_ahead(&self) -> bool {
        let first = self.peek();
        first.kind == TokenKind::EqEq
            && self.peek_next().is_some_and(|next| {
                next.kind == TokenKind::Gt
                    && next.span.file_id == first.span.file_id
                    && next.span.line == first.span.line
                    && first.span.col.checked_add(2) == Some(next.span.col)
            })
    }

    pub(super) fn parse_implies_tail(&mut self, mut left: Expr) -> Result<Expr, String> {
        let long = self.long_implies_ahead();
        if self.allow_implies || long {
            if long || self.peek().kind == TokenKind::FatArrow {
                let span = self.advance().span;
                if long {
                    self.advance();
                }
                self.enter_depth(span)?;
                let mut height = std::mem::take(&mut self.expr_height);
                let right = self.parse_expr_inner(ExprMode::Normal);
                self.leave_depth();
                let right = right?;
                height.extend(1, 1, span)?;
                self.expr_height.binary(height, span)?;
                let not_left = Expr {
                    kind: ExprKind::UnOp(UnOp::Not, Box::new(left)),
                    span,
                };
                left = Expr {
                    kind: ExprKind::BinOp(BinOp::Or, Box::new(not_left), Box::new(right)),
                    span,
                };
            } else if self.peek().kind == TokenKind::Iff {
                let span = self.advance().span;
                let height = std::mem::take(&mut self.expr_height);
                let right = self.parse_binop(ExprMode::Normal)?;
                self.expr_height.binary(height, span)?;
                left = Expr {
                    kind: ExprKind::BinOp(BinOp::Eq, Box::new(left), Box::new(right)),
                    span,
                };
            }
        }
        Ok(left)
    }

    fn coalesce_ahead(&self) -> bool {
        let first = self.peek().span;
        self.peek_next().is_some_and(|t| {
            t.kind == TokenKind::Question
                && t.span.line == first.line
                && first.col.checked_add(1) == Some(t.span.col)
        }) && self.starts_expression(self.pos + 2)
    }

    pub(super) fn starts_expression(&self, pos: usize) -> bool {
        matches!(
            self.kind_at(pos),
            Some(
                TokenKind::Ident(_)
                    | TokenKind::Int(_)
                    | TokenKind::IntMinMag
                    | TokenKind::WideMagnitude(_)
                    | TokenKind::Float(_)
                    | TokenKind::Str(_)
                    | TokenKind::Format(_)
                    | TokenKind::True
                    | TokenKind::False
                    | TokenKind::LParen
                    | TokenKind::LBracket
                    | TokenKind::If
                    | TokenKind::Match
                    | TokenKind::New
                    | TokenKind::Minus
                    | TokenKind::Bang
                    | TokenKind::Dot
            )
        )
    }

    pub(super) fn peek_binop(&self) -> Option<(Infix, u8)> {
        let binary = match self.peek().kind {
            TokenKind::Question if self.coalesce_ahead() => return Some((Infix::Coalesce, 0)),
            TokenKind::WrapAdd => return Some((Infix::Wrapping("wrapping_add"), 8)),
            TokenKind::WrapSub => return Some((Infix::Wrapping("wrapping_sub"), 8)),
            TokenKind::WrapMul => return Some((Infix::Wrapping("wrapping_mul"), 9)),
            TokenKind::OrOr => Some((BinOp::Or, 1)),
            TokenKind::AndAnd => Some((BinOp::And, 2)),
            TokenKind::Pipe => Some((BinOp::BitOr, 3)),
            TokenKind::Caret => Some((BinOp::BitXor, 4)),
            TokenKind::Amp => Some((BinOp::BitAnd, 5)),
            TokenKind::EqEq if !self.long_implies_ahead() => Some((BinOp::Eq, 6)),
            TokenKind::Ne => Some((BinOp::Ne, 6)),
            TokenKind::Lt => Some((BinOp::Lt, 6)),
            TokenKind::Le => Some((BinOp::Le, 6)),
            TokenKind::Gt => Some((BinOp::Gt, 6)),
            TokenKind::Ge => Some((BinOp::Ge, 6)),
            TokenKind::Shl => Some((BinOp::Shl, 7)),
            TokenKind::Shr => Some((BinOp::Shr, 7)),
            TokenKind::Plus => Some((BinOp::Add, 8)),
            TokenKind::Minus => Some((BinOp::Sub, 8)),
            TokenKind::Star => Some((BinOp::Mul, 9)),
            TokenKind::Slash => Some((BinOp::Div, 9)),
            TokenKind::Percent => Some((BinOp::Mod, 9)),
            _ => None,
        };
        binary.map(|(op, prec)| (Infix::Binary(op), prec))
    }

    fn parse_binop(&mut self, mode: ExprMode) -> Result<Expr, String> {
        let origin = self.operand();
        let left = self.parse_cast()?;
        self.binop_tail(left, origin, mode)
    }

    pub(super) fn operand(&self) -> Option<Operand> {
        self.tracking.as_ref()?.operand(self.pos)
    }

    pub(super) fn parse_binop_tail(
        &mut self,
        right: Expr,
        origin: Option<Operand>,
    ) -> Result<Expr, String> {
        self.binop_tail(right, origin, ExprMode::Normal)
    }

    fn binop_tail(
        &mut self,
        mut right: Expr,
        mut origin: Option<Operand>,
        mode: ExprMode,
    ) -> Result<Expr, String> {
        let next_op = |parser: &Self| {
            parser
                .peek_binop()
                .filter(|(op, _)| mode != ExprMode::Pattern || *op != Infix::Binary(BinOp::BitOr))
        };
        if next_op(self).is_some() {
            if let (Some(t), Some(mark)) = (&mut self.tracking, origin) {
                t.group(mark, self.pos);
            }
        }
        let mut pending: Vec<PendingOp> = Vec::new();
        loop {
            let next = next_op(self);

            while let Some(PendingOp {
                left,
                origin: start,
                op,
                height,
                span,
                ..
            }) = pending.pop_if(|p| {
                next.is_none_or(|(op, prec)| {
                    p.prec > prec || (p.prec == prec && op != Infix::Coalesce)
                })
            }) {
                if matches!(op, Infix::Binary(_)) {
                    self.expr_height.binary(height, span)?;
                } else {
                    self.expr_height.merge(height);
                    self.expr_height.extend(1, 1, span)?;
                }
                origin = start;
                if next.is_some() || !pending.is_empty() {
                    if let (Some(t), Some(mark)) = (&mut self.tracking, origin) {
                        t.group(mark, self.pos);
                    }
                }
                right = op.lower(self, left, right, span);
            }
            let Some((op, prec)) = next else {
                return Ok(right);
            };
            let span = self.advance().span;
            let height = std::mem::take(&mut self.expr_height);
            if op == Infix::Coalesce {
                self.advance();
                self.check_chain(pending.len() + 1, "coalescing expression", span)?;
            }
            pending.push(PendingOp {
                left: right,
                origin,
                op,
                prec,
                height,
                span,
            });
            origin = self.operand();
            self.start_node();
            right = self.parse_cast()?;
            self.finish_node();
        }
    }

    fn parse_cast(&mut self) -> Result<Expr, String> {
        let expr = self.parse_unary()?;
        self.parse_cast_tail(expr)
    }

    pub(super) fn parse_cast_tail(&mut self, mut expr: Expr) -> Result<Expr, String> {
        let mut count = 0usize;
        while self.peek_contextual("as")
            && matches!(
                self.peek_next().map(|t| &t.kind),
                Some(TokenKind::Ident(_) | TokenKind::I64 | TokenKind::Bool)
            )
        {
            let span = self.advance().span;
            count += 1;
            self.check_chain(count, "cast chain", span)?;
            if matches!(&self.peek().kind, TokenKind::Ident(name) if self.is_opaque_type(name)) {
                let (first, first_span) = self.expect_ident()?;
                reject_reserved_ident(&first, first_span)?;
                let target = self.finish_qualified_ident(first)?;
                self.expr_height.extend(1, 1, span)?;
                expr = Expr {
                    kind: ExprKind::Cast(Box::new(expr), Type::Struct(target)),
                    span,
                };
                continue;
            }
            let (ty, refinement) = self.parse_type_with_refinement()?;
            if refinement.is_some() || !(ty.is_numeric() || matches!(ty, Type::TypeParam(_))) {
                self.record_failure(span);
                return Err(format!(
                    "line {}:{}: cast target must be an unrefined numeric type, found '{}'",
                    span.line,
                    span.col,
                    display_type(&ty)
                ));
            }
            self.expr_height.extend(1, 1, span)?;
            expr = Expr {
                kind: ExprKind::Cast(Box::new(expr), ty),
                span,
            };
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        let mut ops = Vec::new();
        let min = self.parse_unary_ops(&mut ops)?;
        let added = ops.len();
        let expr = match min {
            Some(span) => {
                self.expr_height.has_child = true;
                Expr {
                    kind: ExprKind::Int(i64::MIN),
                    span,
                }
            }
            None => {
                self.depth += added;
                let res = self.parse_postfix();
                self.depth -= added;
                res?
            }
        };
        self.expr_height.extend(added, added, expr.span)?;
        if matches!(expr.kind, ExprKind::SpecInt(_)) && matches!(ops.last(), Some((UnOp::Neg, _))) {
            self.record_failure(expr.span);
            return Err(format!(
                "line {}:{}: negative integer literal exceeds i64 range",
                expr.span.line, expr.span.col
            ));
        }
        Ok(apply_unary(ops, expr))
    }

    fn parse_unary_ops(&mut self, ops: &mut Vec<(UnOp, Span)>) -> Result<Option<Span>, String> {
        loop {
            let op = match self.peek().kind {
                TokenKind::Minus => UnOp::Neg,
                TokenKind::Bang => UnOp::Not,
                _ => return Ok(None),
            };
            let span = self.advance().span;
            if op == UnOp::Neg && self.peek().kind == TokenKind::IntMinMag {
                self.advance();
                return Ok(Some(span));
            }
            self.check_chain(ops.len() + 1, "unary operator nesting", span)?;
            ops.push((op, span));
        }
    }

    pub(super) fn has_control_postfix(&self) -> bool {
        matches!(
            self.peek().kind,
            TokenKind::Question
                | TokenKind::LParen
                | TokenKind::WrapAdd
                | TokenKind::WrapSub
                | TokenKind::WrapMul
        ) || (self.peek().kind == TokenKind::Dot
            && matches!(self.kind_at(self.pos + 1), Some(TokenKind::Int(_))))
    }

    pub(super) fn parse_control_tail(&mut self, expr: Expr) -> Result<Expr, String> {
        let value = self.parse_postfix_tail(expr, 0)?;
        let value = self.parse_cast_tail(value)?;
        let left = self.parse_binop_tail(value, None)?;
        self.parse_implies_tail(left)
    }

    fn parse_postfix(&mut self) -> Result<Expr, String> {
        let expr = self.parse_primary()?;
        self.parse_postfix_tail(expr, 0)
    }

    pub(super) fn parse_postfix_tail(
        &mut self,
        mut expr: Expr,
        mut count: usize,
    ) -> Result<Expr, String> {
        loop {
            if self.peek().kind == TokenKind::LBracket {
                let span = self.advance().span;
                count += 1;
                self.check_chain(count, "postfix expression", span)?;
                self.enter_depth(span)?;
                let idx_res = self.parse_expr_allow_struct();
                self.leave_depth();
                let idx = idx_res?;
                self.expect(TokenKind::RBracket)?;
                expr = Expr {
                    kind: ExprKind::Index(Box::new(expr), Box::new(idx)),
                    span,
                };
            } else if self.peek().kind == TokenKind::Dot {
                let span = self.advance().span;
                count += 1;
                self.check_chain(count, "postfix expression", span)?;
                let numeric = matches!(self.peek().kind, TokenKind::Int(_));
                let (field, _) = self.field_name()?;
                if numeric && matches!(self.peek().kind, TokenKind::LParen | TokenKind::ColonColon)
                {
                    self.record_failure(span);
                    return Err(format!(
                        "line {}:{}: tuple index is not a method name",
                        span.line, span.col
                    ));
                }
                let mut type_args = Vec::new();
                if self.peek().kind == TokenKind::ColonColon
                    && self.peek_next().map(|t| &t.kind) == Some(&TokenKind::Lt)
                {
                    self.advance();
                    type_args = self.parse_type_args()?;
                }
                if self.peek().kind == TokenKind::LParen {
                    self.enter_depth(span)?;
                    let args_res = self.parse_call_args();
                    self.leave_depth();
                    let args = args_res?;
                    expr = Expr {
                        kind: ExprKind::MethodCall {
                            receiver: Box::new(expr),
                            method: field,
                            args,
                            type_args,
                        },
                        span,
                    };
                } else {
                    expr = Expr {
                        kind: ExprKind::FieldAccess(Box::new(expr), field),
                        span,
                    };
                }
            } else if self.peek().kind == TokenKind::LParen {
                let span = self.peek().span;
                count += 1;
                self.check_chain(count, "postfix expression", span)?;
                self.enter_depth(span)?;
                let args = self.parse_call_args();
                self.leave_depth();
                expr = Expr {
                    kind: ExprKind::MethodCall {
                        receiver: Box::new(expr),
                        method: INVOKE_METHOD.into(),
                        args: args?,
                        type_args: Vec::new(),
                    },
                    span,
                };
            } else if self.peek().kind == TokenKind::Question && !self.coalesce_ahead() {
                self.start_node();
                let span = self.advance().span;
                self.finish_node();
                count += 1;
                self.check_chain(count, "postfix expression", span)?;
                expr = Expr {
                    kind: ExprKind::Try(Box::new(expr)),
                    span,
                };
            } else {
                break;
            }
            self.expr_height.extend(1, 1, expr.span)?;
        }
        Ok(expr)
    }

    pub(super) fn parse_call_args(&mut self) -> Result<Vec<Expr>, String> {
        self.expect(TokenKind::LParen)?;
        let mut args = Vec::new();
        while self.peek().kind != TokenKind::RParen {
            args.push(self.parse_expr_allow_struct()?);
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        self.expect(TokenKind::RParen)?;
        Ok(args)
    }
}

fn apply_unary(ops: Vec<(UnOp, Span)>, expr: Expr) -> Expr {
    ops.into_iter().rev().fold(expr, |x, (op, span)| Expr {
        kind: ExprKind::UnOp(op, Box::new(x)),
        span,
    })
}
