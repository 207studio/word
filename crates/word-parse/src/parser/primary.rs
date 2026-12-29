use super::*;

impl Parser {
    pub(super) fn parse_primary(&mut self) -> Result<Expr, String> {
        let start_span = self.peek().span;
        self.enter_depth(start_span)?;
        let siblings = std::mem::take(&mut self.expr_height);
        let res = self.parse_primary_inner();
        self.leave_depth();
        let expr = res?;
        if self.expr_height.has_child {
            self.expr_height.extend(1, 1, start_span)?;
        }
        self.expr_height.has_child = true;
        self.expr_height.merge(siblings);
        Ok(expr)
    }

    fn parse_primary_inner(&mut self) -> Result<Expr, String> {
        let tok = self.advance();
        match tok.kind {
            TokenKind::IntMinMag | TokenKind::WideMagnitude(_) if self.in_predicate => {
                self.record_failure(tok.span);
                Err(format!(
                    "line {}:{}: wide integer refinement bounds require range syntax",
                    tok.span.line, tok.span.col
                ))
            }
            TokenKind::Format(text) => self.parse_format(&text, tok.span),
            TokenKind::LParen => self.parse_paren(tok.span),
            TokenKind::LBracket => self.parse_array_lit(tok.span),
            TokenKind::Dot => self.parse_contextual_variant(tok.span),
            TokenKind::If => self.parse_if_expr(tok),
            TokenKind::Match => self.parse_match_expr(tok.span),
            TokenKind::New => self.parse_new_resource(tok.span),
            TokenKind::Pipe | TokenKind::OrOr => self.parse_closure(tok.span, false, tok.kind),
            TokenKind::Ident(name) if name == "move" && self.closure_ahead() => {
                let open = self.advance();
                self.parse_closure(tok.span, true, open.kind)
            }
            TokenKind::Ident(name)
                if matches!(name.as_str(), "forall" | "exists")
                    && matches!(self.peek().kind, TokenKind::Ident(_)) =>
            {
                self.parse_quantifier(name == "forall", tok.span)
            }
            TokenKind::Ident(name) => self.parse_path(name, tok.span),
            TokenKind::Ret if self.in_postcondition => Ok(Expr {
                kind: ExprKind::Var("ret".to_string()),
                span: tok.span,
            }),
            _ => {
                let span = tok.span;
                literal(tok).inspect_err(|_| self.record_failure(span))
            }
        }
    }

    fn parse_quantifier(&mut self, forall: bool, span: Span) -> Result<Expr, String> {
        let (binder, site) = self.expect_ident()?;
        reject_reserved_ident(&binder, site)?;
        self.expect(TokenKind::In)?;
        let lower = Box::new(self.parse_expr_no_struct()?);
        let inclusive = self.peek().kind == TokenKind::DotDotEq;
        self.expect(if inclusive {
            TokenKind::DotDotEq
        } else {
            TokenKind::DotDot
        })?;
        let saved = std::mem::replace(&mut self.allow_implies, false);
        let upper = self.parse_expr_no_struct();
        self.allow_implies = saved;
        let upper = Box::new(upper?);
        self.expect(TokenKind::FatArrow)?;
        let body = Box::new(self.with_local_bindings([binder.clone()], Self::parse_expr)?);
        Ok(Expr {
            kind: ExprKind::Quantifier {
                forall,
                binder,
                lower,
                upper,
                inclusive,
                body,
            },
            span,
        })
    }

    fn parse_paren(&mut self, span: Span) -> Result<Expr, String> {
        if self.peek().kind == TokenKind::RParen {
            self.advance();
            return Ok(Expr {
                kind: ExprKind::Unit,
                span,
            });
        }
        let start = self.pos;
        let inner = self.parse_expr_allow_struct()?;
        if self.peek().kind == TokenKind::Comma {
            return self.tuple_tail(inner, span);
        }
        self.expect_close(TokenKind::RParen, self.pos == start + 1)?;
        Ok(inner)
    }

    fn parse_array_lit(&mut self, span: Span) -> Result<Expr, String> {
        if self.peek().kind == TokenKind::RBracket {
            self.advance();
            return Ok(Expr {
                kind: ExprKind::ArrayLit(Vec::new()),
                span,
            });
        }
        let start = self.pos;
        let first = self.parse_expr_allow_struct()?;
        if self.peek().kind == TokenKind::Semi {
            self.advance();
            let len_tok = self.advance();
            let kind = match len_tok.kind {
                TokenKind::Int(v) if v >= 0 => ExprKind::ArrayRepeat(Box::new(first), v as usize),
                TokenKind::Ident(const_name) => {
                    let full_name = self.finish_qualified_ident(const_name)?;
                    if let Some(&v) = self.local_consts.get(&full_name) {
                        if v < 0 {
                            self.record_failure(len_tok.span);
                            return Err(format!(
                                "line {}:{}: negative array repeat length const '{}' = {}",
                                len_tok.span.line, len_tok.span.col, full_name, v
                            ));
                        }
                        ExprKind::ArrayRepeat(Box::new(first), v as usize)
                    } else {
                        ExprKind::ArrayRepeatConst(Box::new(first), full_name)
                    }
                }
                _ => {
                    self.record_failure(len_tok.span);
                    return Err(format!(
                        "line {}:{}: expected non-negative integer or const identifier in array repeat literal",
                        len_tok.span.line, len_tok.span.col
                    ));
                }
            };
            self.expect(TokenKind::RBracket)?;
            return Ok(Expr { kind, span });
        }
        let mut elems = vec![first];
        while self.peek().kind == TokenKind::Comma {
            self.advance();
            if self.peek().kind == TokenKind::RBracket {
                break;
            }
            elems.push(self.parse_expr_allow_struct()?);
        }
        self.expect_close(TokenKind::RBracket, self.pos == start + 1)?;
        Ok(Expr {
            kind: ExprKind::ArrayLit(elems),
            span,
        })
    }

    fn parse_new_resource(&mut self, span: Span) -> Result<Expr, String> {
        let (first, _) = self.expect_ident()?;
        let name = self.finish_qualified_ident(first)?;
        self.expect(TokenKind::At)?;
        let (state, _) = self.expect_ident()?;
        Ok(Expr {
            kind: ExprKind::NewResource { name, state },
            span,
        })
    }

    pub(super) fn parse_path_head(
        &mut self,
        name: String,
    ) -> Result<(Vec<String>, Vec<Type>, usize), String> {
        let mut segments = vec![if name == "Self" {
            if let Some(ref self_ty) = self.self_ty {
                match self_ty {
                    Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => n.clone(),
                    _ => name,
                }
            } else {
                name
            }
        } else {
            name
        }];
        let mut type_args = Vec::new();
        let mut generic_at = 0;
        loop {
            if self.peek().kind == TokenKind::ColonColon {
                self.advance();
                if type_args.is_empty() && self.peek().kind == TokenKind::Lt {
                    type_args = self.parse_type_args()?;
                    generic_at = segments.len();
                } else {
                    let (seg, sspan) = self.expect_member_ident()?;
                    reject_reserved_ident(&seg, sspan)?;
                    segments.push(seg);
                }
            } else if type_args.is_empty()
                && self.peek().kind == TokenKind::Lt
                && self.generic_args_ahead(&segments)
            {
                type_args = self.parse_type_args()?;
                generic_at = segments.len();
            } else {
                break;
            }
        }
        Ok((segments, type_args, generic_at))
    }

    fn parse_path(&mut self, name: String, span: Span) -> Result<Expr, String> {
        reject_reserved_ident(&name, span)?;
        let (mut segments, type_args, generic_at) = self.parse_path_head(name)?;
        if self.peek().kind == TokenKind::Bang
            && self.kind_at(self.pos + 1) == Some(&TokenKind::LParen)
        {
            return Err(self.syntax_error(
                "WORD does not use Rust macros; use `io.println(...)` with `eff { io }`",
            ));
        }
        if !type_args.is_empty() {
            return self.finish_generic_path(segments, type_args, generic_at, span);
        }
        if segments.len() > 1 {
            return self.parse_qualified_path(segments, span);
        }
        let name = segments.remove(0);
        if self.allow_struct_lit
            && (self.struct_names.contains(&name) || self.opaque_names)
            && self.peek().kind == TokenKind::LBrace
        {
            return self.parse_struct_lit(name, Vec::new(), span);
        }
        if self.peek().kind == TokenKind::Dot
            && !matches!(self.kind_at(self.pos + 1), Some(TokenKind::Int(_)))
            && (is_builtin_ns(&name) || self.intrinsic_call_ahead(&name))
        {
            return self.parse_intrinsic_path(name, span);
        }
        if self.peek().kind == TokenKind::LParen {
            let args = self.parse_call_args()?;
            return Ok(Expr {
                kind: ExprKind::Call {
                    callee: name,
                    args,
                    type_args: Vec::new(),
                },
                span,
            });
        }
        if matches!(name.as_str(), "iface" | "impl" | "drop" | "extern") {
            self.record_failure(span);
            return Err(expected_expression(span, TokenKind::Ident(name)));
        }
        Ok(Expr {
            kind: ExprKind::Var(name),
            span,
        })
    }

    fn parse_qualified_path(
        &mut self,
        mut segments: Vec<String>,
        span: Span,
    ) -> Result<Expr, String> {
        let full_path = segments.join("::");
        if self.peek().kind == TokenKind::LParen {
            let args = self.parse_call_args()?;
            if !args.is_empty() {
                let variant_seg = segments.last().unwrap();
                let type_seg = &segments[segments.len() - 2];
                let enum_path = segments[..segments.len() - 1].join("::");
                let is_known_enum = self.enum_names.contains(&enum_path);
                let looks_like_enum = starts_with_ascii_upper(type_seg)
                    && starts_with_ascii_upper(variant_seg)
                    && !self.struct_names.contains(&enum_path);
                let declared = self
                    .variant_names
                    .get(&enum_path)
                    .is_some_and(|names| names.contains(variant_seg));
                if declared
                    || looks_like_enum
                    || (is_known_enum && (args.len() == 1 || starts_with_ascii_upper(variant_seg)))
                {
                    let variant = segments.pop().unwrap();
                    let enum_name = segments.join("::");
                    let payload = self.payload_expr(args, span)?;
                    return Ok(Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name,
                            variant,
                            payload: Some(Box::new(payload)),
                            type_args: Vec::new(),
                        },
                        span,
                    });
                }
            }
            return Ok(Expr {
                kind: ExprKind::Call {
                    callee: full_path,
                    args,
                    type_args: Vec::new(),
                },
                span,
            });
        }
        if self.allow_struct_lit && self.peek().kind == TokenKind::LBrace {
            return self.parse_struct_lit(full_path, Vec::new(), span);
        }
        let variant = segments.pop().unwrap();
        let enum_name = segments.join("::");
        Ok(Expr {
            kind: ExprKind::EnumVariant {
                enum_name,
                variant,
                payload: None,
                type_args: Vec::new(),
            },
            span,
        })
    }

    fn parse_intrinsic_path(&mut self, name: String, span: Span) -> Result<Expr, String> {
        let mut type_args = Vec::new();
        let mut full = name;
        while self.peek().kind == TokenKind::Dot {
            self.advance();
            let (sub, _) = self.expect_ident()?;
            full.push('.');
            full.push_str(&sub);
        }
        if self.peek().kind == TokenKind::ColonColon {
            let sep = self.advance();
            if !full.starts_with("mem.") || self.peek().kind != TokenKind::Lt {
                self.record_failure(sep.span);
                return Err(format!(
                    "line {}:{}: unexpected `::` after '{}' (type arguments are only accepted on `mem.*` intrinsics)",
                    sep.span.line, sep.span.col, full
                ));
            }
            type_args = self.parse_type_args()?;
            if self.peek().kind != TokenKind::LParen {
                self.record_failure(sep.span);
                return Err(format!(
                    "line {}:{}: type arguments on '{}' must be followed by `(`",
                    sep.span.line, sep.span.col, full
                ));
            }
        }
        if self.peek().kind == TokenKind::LParen {
            let args = self.parse_call_args()?;
            return Ok(Expr {
                kind: ExprKind::Call {
                    callee: full,
                    args,
                    type_args,
                },
                span,
            });
        }
        Ok(Expr {
            kind: ExprKind::Var(full),
            span,
        })
    }

    #[inline(never)]
    fn parse_contextual_variant(&mut self, span: Span) -> Result<Expr, String> {
        let (variant, _) = self.expect_ident()?;
        let payload = if self.peek().kind == TokenKind::LParen {
            let args = self.parse_call_args()?;
            Some(Box::new(self.payload_expr(args, span)?))
        } else {
            None
        };
        Ok(Expr {
            kind: ExprKind::EnumVariant {
                enum_name: String::new(),
                variant,
                payload,
                type_args: Vec::new(),
            },
            span,
        })
    }

    pub(super) fn parse_value_subject(&mut self, keyword: Token) -> Result<Expr, String> {
        let binary_only = self.peek().kind != TokenKind::Minus && self.peek_binop().is_some();
        if binary_only
            || matches!(
                self.peek().kind,
                TokenKind::Semi
                    | TokenKind::Comma
                    | TokenKind::RParen
                    | TokenKind::RBracket
                    | TokenKind::RBrace
                    | TokenKind::FatArrow
                    | TokenKind::Iff
                    | TokenKind::Eof
            )
        {
            self.record_failure(keyword.span);
            return Err(expected_expression(keyword.span, keyword.kind));
        }
        self.parse_expr_no_struct()
    }

    #[inline(never)]
    fn parse_if_expr(&mut self, keyword: Token) -> Result<Expr, String> {
        let span = keyword.span;
        if self.peek().kind == TokenKind::Let {
            let (scrutinee, arms) = self.if_let(true)?;
            return Ok(Expr {
                span,
                kind: ExprKind::MatchExpr {
                    scrutinee: Box::new(scrutinee),
                    arms,
                },
            });
        }
        let cond = self.parse_value_subject(keyword)?;
        let mut then_body = self.parse_block()?;
        promote_tail_value_stmt(&mut then_body);
        self.expect(TokenKind::Else)?;
        let else_body = if self.peek().kind == TokenKind::If {
            let nested = self.parse_primary()?;
            let nspan = nested.span;
            vec![Stmt {
                kind: StmtKind::Expr(nested),
                span: nspan,
            }]
        } else {
            let mut b = self.parse_block()?;
            promote_tail_value_stmt(&mut b);
            b
        };
        Ok(Expr {
            kind: ExprKind::IfExpr {
                cond: Box::new(cond),
                then_body,
                else_body,
            },
            span,
        })
    }

    #[inline(never)]
    fn parse_match_expr(&mut self, span: Span) -> Result<Expr, String> {
        self.pos -= 1;
        let (scrutinee, arms, _) = self.parse_match_expr_arms()?;
        Ok(Expr {
            kind: ExprKind::MatchExpr {
                scrutinee: Box::new(scrutinee),
                arms,
            },
            span,
        })
    }

    fn intrinsic_call_ahead(&self, name: &str) -> bool {
        (matches!(
            name,
            "thread" | "atomic" | "sync" | "rt" | "time" | "math" | "bits"
        ) || (name == "fmt"
            && matches!(self.kind_at(self.pos + 1),Some(TokenKind::Ident(s)) if s == "float_byte")))
            && matches!(self.kind_at(self.pos + 1), Some(TokenKind::Ident(_)))
            && self.kind_at(self.pos + 2) == Some(&TokenKind::LParen)
    }

    fn finish_generic_path(
        &mut self,
        mut segments: Vec<String>,
        type_args: Vec<Type>,
        generic_at: usize,
        span: Span,
    ) -> Result<Expr, String> {
        let error = |what: &str| format!("line {}:{}: {}", span.line, span.col, what);
        if segments.len() > generic_at {
            if segments.len() != generic_at + 1 {
                self.record_failure(span);
                return Err(error("expected one variant name after generic arguments"));
            }
            let last_seg = segments.last().unwrap().clone();
            let declared = self
                .variant_names
                .get(&segments[..generic_at].join("::"))
                .is_some_and(|names| names.contains(&last_seg));
            if !declared
                && !starts_with_ascii_upper(&last_seg)
                && self.peek().kind == TokenKind::LParen
            {
                let args = self.parse_call_args()?;
                return Ok(Expr {
                    kind: ExprKind::Call {
                        callee: segments.join("::"),
                        args,
                        type_args,
                    },
                    span,
                });
            }
            let variant = segments.pop().unwrap();
            let payload = if self.peek().kind == TokenKind::LParen {
                let args = self.parse_call_args()?;
                Some(Box::new(self.payload_expr(args, span)?))
            } else {
                None
            };
            return Ok(Expr {
                kind: ExprKind::EnumVariant {
                    enum_name: segments.join("::"),
                    variant,
                    payload,
                    type_args,
                },
                span,
            });
        }
        let path = segments.join("::");
        if self.peek().kind == TokenKind::LParen {
            let args = self.parse_call_args()?;
            return Ok(Expr {
                kind: ExprKind::Call {
                    callee: path,
                    args,
                    type_args,
                },
                span,
            });
        }
        if self.allow_struct_lit && self.peek().kind == TokenKind::LBrace {
            return self.parse_struct_lit(path, type_args, span);
        }
        self.record_failure(span);
        Err(error(
            "generic arguments must be followed by `(`, `{` or `::`",
        ))
    }

    fn parse_struct_lit(
        &mut self,
        name: String,
        type_args: Vec<Type>,
        span: Span,
    ) -> Result<Expr, String> {
        self.expect(TokenKind::LBrace)?;
        let mut fields = Vec::new();
        while self.peek().kind != TokenKind::RBrace {
            let (fname, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let fval = self.parse_expr_allow_struct()?;
            fields.push((fname, fval));
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            } else {
                break;
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(Expr {
            kind: ExprKind::StructLit {
                name,
                fields,
                type_args,
            },
            span,
        })
    }
}

pub(super) fn expected_expression(span: Span, found: TokenKind) -> String {
    format!(
        "line {}:{}: expected expression, found {found}",
        span.line, span.col
    )
}

fn literal(tok: Token) -> Result<Expr, String> {
    match tok.kind {
        TokenKind::Int(n) => Ok(Expr {
            kind: ExprKind::Int(n),
            span: tok.span,
        }),
        TokenKind::IntMinMag => Ok(Expr {
            kind: ExprKind::SpecInt(BoundLit(i128::from(i64::MAX) + 1)),
            span: tok.span,
        }),
        TokenKind::WideMagnitude(n) => Ok(Expr {
            kind: ExprKind::SpecInt(BoundLit(i128::from(n))),
            span: tok.span,
        }),
        TokenKind::True => Ok(Expr {
            kind: ExprKind::Bool(true),
            span: tok.span,
        }),
        TokenKind::False => Ok(Expr {
            kind: ExprKind::Bool(false),
            span: tok.span,
        }),
        TokenKind::Float(bits) => Ok(Expr {
            kind: ExprKind::Float(bits),
            span: tok.span,
        }),
        TokenKind::Str(s) => Ok(Expr {
            kind: ExprKind::Str(s),
            span: tok.span,
        }),
        other => Err(expected_expression(tok.span, other)),
    }
}

pub(super) fn starts_with_ascii_upper(s: &str) -> bool {
    s.bytes().next().is_some_and(|b| b.is_ascii_uppercase())
}

fn is_builtin_ns(name: &str) -> bool {
    matches!(
        name,
        "io" | "os" | "mem" | "str" | "clock" | "hw" | "slice" | "fs" | "net"
    )
}
